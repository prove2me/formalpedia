-- Prove2me | solution 1 for AdvFaultPCP.lemma_2_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:22:52.437365+00:00
-- url     : https://prove2.me/submissions/4a27968d-e7e5-4cd0-86f4-f807b34a49fe

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP

open Classical

namespace L222

variable {F N : Type*} [Field F]

lemma mask_mask (A : Finset N) (s : N → F) :
    Circuit.mask A (Circuit.mask A s) = Circuit.mask A s := by
  funext j
  by_cases h : j ∈ A <;> simp [Circuit.mask, h]

lemma mask_runF (R : Circuit F N) (Fa : Fault F N) (Y : N → F) (t : ℕ) :
    Circuit.mask (R.act t) (R.runF Fa Y t) = R.runF Fa Y t := by
  cases t with
  | zero => simp only [Circuit.runF, mask_mask]
  | succ t => simp only [Circuit.runF, mask_mask]

lemma runF_zero_out (R : Circuit F N) (Fa : Fault F N) (Y : N → F) (t : ℕ) (j : N)
    (hj : j ∉ R.act t) : R.runF Fa Y t j = 0 := by
  rw [← mask_runF]
  simp [Circuit.mask, hj]

/-- The fault of the second circuit inside the sequential composition. -/
def shiftF (T1 : ℕ) (Fa : Fault F N) : Fault F N := fun t => Fa (t + T1)

lemma seq_act_le (R1 R2 : Circuit F N) {t : ℕ} (ht : t ≤ R1.T) :
    (Circuit.seqComp R1 R2).act t = R1.act t := by
  simp [Circuit.seqComp, ht]

lemma seq_act_gt (R1 R2 : Circuit F N) {t : ℕ} (ht : R1.T < t) :
    (Circuit.seqComp R1 R2).act t = R2.act (t - R1.T) := by
  simp [Circuit.seqComp, Nat.not_le.mpr ht]

lemma seq_runF_le (R1 R2 : Circuit F N) (Fa : Fault F N) (Y : N → F) :
    ∀ t, t ≤ R1.T → (Circuit.seqComp R1 R2).runF Fa Y t = R1.runF Fa Y t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Circuit.runF, seq_act_le R1 R2 (Nat.zero_le _)]
  | succ t ih =>
    intro ht
    simp only [Circuit.runF]
    rw [ih (by omega), seq_act_le R1 R2 ht]
    have hl : (Circuit.seqComp R1 R2).layer t = R1.layer t := by
      simp [Circuit.seqComp, show t < R1.T by omega]
    rw [hl]

lemma seq_runF_gt (R1 R2 : Circuit F N) (hact : R2.act 0 = R1.act R1.T) (Fa : Fault F N)
    (Y : N → F) : ∀ t, (Circuit.seqComp R1 R2).runF Fa Y (R1.T + t) =
      R2.runF (shiftF R1.T Fa) (R1.runF Fa Y R1.T) t := by
  intro t
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    rw [seq_runF_le R1 R2 Fa Y R1.T le_rfl]
    simp only [Circuit.runF]
    rw [hact, mask_runF]
  | succ t ih =>
    rw [← Nat.add_assoc]
    simp only [Circuit.runF]
    rw [ih, seq_act_gt R1 R2 (by omega)]
    have hl : (Circuit.seqComp R1 R2).layer (R1.T + t) = R2.layer t := by
      simp [Circuit.seqComp]
    rw [hl, show R1.T + t + 1 - R1.T = t + 1 by omega]
    simp only [shiftF, Nat.add_comm t R1.T]

lemma push_out {ι : Type*} (R : Circuit F N) (e : ι → N) (he : Set.range e = ↑(R.act R.T))
    (s : N → F) (hs : ∀ j, j ∉ R.act R.T → s j = 0) :
    Circuit.push e (fun i => s (e i)) = s := by
  funext j
  unfold Circuit.push
  split_ifs with h
  · show s (e h.choose) = s j
    rw [h.choose_spec]
  · symm
    apply hs
    intro hj
    have : j ∈ Set.range e := by rw [he]; exact hj
    exact h this

lemma avoids_mono {α : Type*} {ℰ : Set (Finset α)} {S S' : Set α} (hS : S' ⊆ S)
    (h : Avoids ℰ S) : Avoids ℰ S' :=
  fun E hE hES' => h E hE (hES'.trans hS)

lemma faultSupp1 (R1 R2 : Circuit F N) (Fa : Fault F N) :
    R1.faultSupp Fa ⊆ (Circuit.seqComp R1 R2).faultSupp Fa := by
  rintro ⟨j, t⟩ ⟨h1, h2, h3, s, hs, hne⟩
  simp only at h1 h2 h3 hs hne
  refine ⟨h1, ?_, ?_, s, ?_, hne⟩
  · show t ≤ R1.T + R2.T
    omega
  · show j ∈ (Circuit.seqComp R1 R2).act t
    rw [seq_act_le R1 R2 h2]; exact h3
  · intro i hi
    rw [seq_act_le R1 R2 h2] at hi
    exact hs i hi

lemma faultSupp2 (R1 R2 : Circuit F N) (Fa : Fault F N) (p : N × ℕ)
    (hp : p ∈ R2.faultSupp (shiftF R1.T Fa)) :
    (p.1, p.2 + R1.T) ∈ (Circuit.seqComp R1 R2).faultSupp Fa := by
  obtain ⟨j, t⟩ := p
  obtain ⟨h1, h2, h3, s, hs, hne⟩ := hp
  simp only at h1 h2 h3 hs hne ⊢
  have hgt : R1.T < t + R1.T := by omega
  refine ⟨by omega, ?_, ?_, s, ?_, ?_⟩
  · show t + R1.T ≤ R1.T + R2.T
    omega
  · rw [seq_act_gt R1 R2 hgt, show t + R1.T - R1.T = t by omega]; exact h3
  · intro i hi
    rw [seq_act_gt R1 R2 hgt, show t + R1.T - R1.T = t by omega] at hi
    exact hs i hi
  · simp only [shiftF] at hne
    rwa [show t + R1.T - 1 = t - 1 + R1.T by omega]

lemma tranSupp1 (R1 R2 : Circuit F N) (Fa : Fault F N) (Y : N → F) :
    R1.tranSupp Fa Y ⊆ (Circuit.seqComp R1 R2).tranSupp Fa Y := by
  rintro ⟨j, t⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · show t ≤ R1.T + R2.T
    omega
  · show j ∈ (Circuit.seqComp R1 R2).act t
    rw [seq_act_le R1 R2 h1]; exact h2
  · show (Circuit.seqComp R1 R2).runF Fa Y t j ≠ 0
    rw [seq_runF_le R1 R2 Fa Y t h1]; exact h3

lemma tranSupp1_iff (R1 R2 : Circuit F N) (Fa : Fault F N) (Y : N → F) (p : N × ℕ)
    (hp : p.2 ≤ R1.T) :
    p ∈ (Circuit.seqComp R1 R2).tranSupp Fa Y ↔ p ∈ R1.tranSupp Fa Y := by
  obtain ⟨j, t⟩ := p
  simp only at hp
  constructor
  · rintro ⟨_, h2, h3⟩
    simp only at h2 h3
    rw [seq_act_le R1 R2 hp] at h2
    rw [seq_runF_le R1 R2 Fa Y t hp] at h3
    exact ⟨hp, h2, h3⟩
  · exact fun h => tranSupp1 R1 R2 Fa Y h

lemma tranSupp2_iff (R1 R2 : Circuit F N) (hact : R2.act 0 = R1.act R1.T) (Fa : Fault F N)
    (Y : N → F) (p : N × ℕ) :
    (p.1, p.2 + R1.T) ∈ (Circuit.seqComp R1 R2).tranSupp Fa Y ↔
      p ∈ R2.tranSupp (shiftF R1.T Fa) (R1.runF Fa Y R1.T) := by
  obtain ⟨j, t⟩ := p
  have hact' : (Circuit.seqComp R1 R2).act (t + R1.T) = R2.act t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      rw [Nat.zero_add, seq_act_le R1 R2 le_rfl, hact]
    · rw [seq_act_gt R1 R2 (by omega), show t + R1.T - R1.T = t by omega]
  have hrun : (Circuit.seqComp R1 R2).runF Fa Y (t + R1.T) =
      R2.runF (shiftF R1.T Fa) (R1.runF Fa Y R1.T) t := by
    rw [Nat.add_comm, seq_runF_gt R1 R2 hact]
  simp only [Circuit.tranSupp, Set.mem_setOf_eq, hact', hrun]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simp only [Circuit.seqComp] at h1; omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simp only [Circuit.seqComp]; omega, h2, h3⟩

end L222

open L222 in
theorem solution {F N ι1 ι2 ι3 M1 M2 M3 : Type*} [Field F] [Fintype F] [Fintype N]
    (R1 R2 : Circuit F N) (e1 : ι1 → N) (e2 : ι2 → N) (e3 : ι3 → N)
    (E1run E1det E2run E2det : Set (Finset (N × ℕ)))
    (D1 : DCode F ι1 M1) (D2 : DCode F ι2 M2) (D3 : DCode F ι3 M3)
    (O1 : Set (M1 → M2)) (O2 : Set (M2 → M3))
    (hw1 : WithinTimes E1run R1.T) (hw1' : WithinTimes E1det R1.T)
    (hw2 : WithinTimes E2run R2.T) (hw2' : WithinTimes E2det R2.T)
    (h1 : IsFDGadget R1 e1 e2 E1run D1 D2 E1det O1)
    (h2 : IsFDGadget R2 e2 e3 E2run D2 D3 E2det O2) :
    IsFDGadget (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run) D1 D3
        (E1det ∪ shiftFam R1.T E2det) {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = o2 ∘ o1} ∧
      (IsMending R1 e1 e2 E1run D2 E1det O1 →
        IsMending (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run) D3
          (E1det ∪ shiftFam R1.T E2det) {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = o2 ∘ o1}) := by
  obtain ⟨hio1, hcor1, hdet1⟩ := h1
  obtain ⟨hio2, hcor2, hdet2⟩ := h2
  obtain ⟨hinj1, hran1, hinj2, hran2⟩ := hio1
  obtain ⟨hinj2', hran2', hinj3, hran3⟩ := hio2
  have hact : R2.act 0 = R1.act R1.T := by
    apply Finset.coe_injective
    rw [← hran2', ← hran2]
  set S := Circuit.seqComp R1 R2 with hS
  -- the state handed over from `R¹` to `R²`
  have hpush : ∀ (Fa : Fault F N) (y : ι1 → F),
      Circuit.push e2 (R1.outF Fa e1 e2 y) = R1.runF Fa (Circuit.push e1 y) R1.T := by
    intro Fa y
    exact push_out R1 e2 hran2 _ (fun j hj => runF_zero_out R1 Fa _ R1.T j hj)
  have hout : ∀ (Fa : Fault F N) (y : ι1 → F),
      S.outF Fa e1 e3 y = R2.outF (shiftF R1.T Fa) e2 e3 (R1.outF Fa e1 e2 y) := by
    intro Fa y
    funext i
    simp only [Circuit.outF]
    rw [show S.T = R1.T + R2.T from rfl, seq_runF_gt R1 R2 hact, ← hpush]
  -- avoiding the composite family splits into the two families
  have havsplit : ∀ Fa : Fault F N, Avoids (E1run ∪ shiftFam R1.T E2run) (S.faultSupp Fa) →
      Avoids E1run (R1.faultSupp Fa) ∧ Avoids E2run (R2.faultSupp (shiftF R1.T Fa)) := by
    intro Fa hav
    refine ⟨?_, ?_⟩
    · intro E hE hsub
      exact hav E (Or.inl hE) (hsub.trans (faultSupp1 R1 R2 Fa))
    · intro E hE hsub
      apply hav (E.image (fun p => (p.1, p.2 + R1.T))) (Or.inr ⟨E, hE, rfl⟩)
      intro q hq
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact faultSupp2 R1 R2 Fa p (hsub hp)
  -- detection by the second gadget transfers to the composite
  have hdet2' : ∀ (Fa : Fault F N) (y : ι1 → F) (E : Finset (N × ℕ)),
      (↑E : Set (N × ℕ)) ⊆ R2.tranSupp (shiftF R1.T Fa) (Circuit.push e2 (R1.outF Fa e1 e2 y)) →
      (↑(E.image (fun p => (p.1, p.2 + R1.T))) : Set (N × ℕ)) ⊆
        S.tranSupp Fa (Circuit.push e1 y) := by
    intro Fa y E hE q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have := hE hp
    rw [hpush] at this
    exact (tranSupp2_iff R1 R2 hact Fa _ p).mpr this
  have hIO : S.IOLabels e1 e3 := by
    refine ⟨hinj1, ?_, hinj3, ?_⟩
    · rw [hran1, seq_act_le R1 R2 (Nat.zero_le _)]
    · rw [hran3]
      show (↑(R2.act R2.T) : Set N) = ↑(S.act (R1.T + R2.T))
      rcases Nat.eq_zero_or_pos R2.T with h0 | hpos
      · rw [h0, Nat.add_zero, seq_act_le R1 R2 le_rfl, ← hact]
      · rw [seq_act_gt R1 R2 (by omega), show R1.T + R2.T - R1.T = R2.T by omega]
  have hcor : FDCorrect S e1 e3 D1 D3 (E1det ∪ shiftFam R1.T E2det)
      {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = o2 ∘ o1} := by
    intro x
    obtain ⟨⟨o1, ho1, hx1⟩, hd1⟩ := hcor1 x
    obtain ⟨⟨o2, ho2, hx2⟩, hd2⟩ := hcor2 (o1 x)
    refine ⟨⟨o2 ∘ o1, ⟨o1, ho1, o2, ho2, rfl⟩, ?_⟩, ?_⟩
    · rw [hout, show shiftF R1.T (Circuit.noFault : Fault F N) = Circuit.noFault from rfl, hx1,
        hx2]
      rfl
    · rintro E (hE | ⟨E', hE', rfl⟩) p hp
      · have hpT := (hw1' E hE p hp).2
        rw [tranSupp1_iff R1 R2 _ _ p hpT]
        exact hd1 E hE p hp
      · simp only [Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [tranSupp2_iff R1 R2 hact _ _ q, ← hpush, hx1]
        exact hd2 E' hE' q hq
  refine ⟨⟨hIO, hcor, ?_⟩, ?_⟩
  · intro x y hdev Fa _ hav
    obtain ⟨hav1, hav2⟩ := havsplit Fa hav
    rcases hdet1 x y hdev Fa trivial hav1 with hd | ⟨E, hE, hEs⟩
    · obtain ⟨c, ⟨o1, ho1, rfl⟩, hc⟩ := hd
      have hdev2 : IsDev D2.bad {D2.enc (o1 x)} (R1.outF Fa e1 e2 y) :=
        ⟨_, rfl, hc⟩
      rcases hdet2 (o1 x) _ hdev2 (shiftF R1.T Fa) trivial hav2 with hd' | ⟨E, hE, hEs⟩
      · obtain ⟨c', ⟨o2, ho2, rfl⟩, hc'⟩ := hd'
        left
        refine ⟨D3.enc (o2 (o1 x)), ⟨o2 ∘ o1, ⟨o1, ho1, o2, ho2, rfl⟩, rfl⟩, ?_⟩
        rw [hout]
        exact hc'
      · right
        exact ⟨_, Or.inr ⟨E, hE, rfl⟩, hdet2' Fa y E hEs⟩
    · right
      exact ⟨E, Or.inl hE, hEs.trans (tranSupp1 R1 R2 Fa _)⟩
  · intro hm1 y Fa _ hav
    obtain ⟨hav1, hav2⟩ := havsplit Fa hav
    rcases hm1 y Fa trivial hav1 with ⟨x', hd⟩ | ⟨E, hE, hEs⟩
    · obtain ⟨c, ⟨o1, ho1, rfl⟩, hc⟩ := hd
      have hdev2 : IsDev D2.bad {D2.enc (o1 x')} (R1.outF Fa e1 e2 y) :=
        ⟨_, rfl, hc⟩
      rcases hdet2 (o1 x') _ hdev2 (shiftF R1.T Fa) trivial hav2 with hd' | ⟨E, hE, hEs⟩
      · obtain ⟨c', ⟨o2, ho2, rfl⟩, hc'⟩ := hd'
        left
        refine ⟨x', D3.enc (o2 (o1 x')), ⟨o2 ∘ o1, ⟨o1, ho1, o2, ho2, rfl⟩, rfl⟩, ?_⟩
        rw [hout]
        exact hc'
      · right
        exact ⟨_, Or.inr ⟨E, hE, rfl⟩, hdet2' Fa y E hEs⟩
    · right
      exact ⟨E, Or.inl hE, hEs.trans (tranSupp1 R1 R2 Fa _)⟩
