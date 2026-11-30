-- Prove2me | solution 1 for RecGaussColoring.Main.B2R.combine_rand
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:50:50.478896+00:00
-- url     : https://prove2.me/submissions/56f26ce2-540f-42e7-9aa9-e72c87283f0a

import Definitions.hex_57.hex_db.Def_RecGaussColoring_B2R_C3
set_option maxHeartbeats 1000000
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace MM
def cnt {n : ℕ} (S : Finset (Fin n)) (t : ℕ) : ℕ := (S.filter fun i => i.val < t).card
theorem cnt_zero {n : ℕ} (S : Finset (Fin n)) : cnt S 0 = 0 := by simp [cnt]
theorem cnt_full {n : ℕ} (S : Finset (Fin n)) : cnt S n = S.card := by
  unfold cnt; rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]
theorem cnt_le {n : ℕ} (S : Finset (Fin n)) (t : ℕ) : cnt S t ≤ S.card := Finset.card_filter_le _ _
theorem cnt_succ {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    cnt S (t + 1) = cnt S t + if (⟨t, ht⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · have e : (S.filter fun i => i.val < t + 1) = insert ⟨t, ht⟩ (S.filter fun i => i.val < t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
        · exact Or.inr ⟨hi, h'⟩
        · exact Or.inl (Fin.ext h')
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨h, by simp⟩
        · exact ⟨hi, by omega⟩
    rw [e, Finset.card_insert_eq_ite, if_neg (by simp)]
  · rw [add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hlt⟩
      refine ⟨hi, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
      · exact h'
      · exfalso; apply h; have : i = ⟨t, ht⟩ := Fin.ext h'; rw [← this]; exact hi
    · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
def CI (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (g : GS I.n) (S : Finset (Fin I.n)) (t : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  (∀ a, a ≠ 23 → a ≠ 32 → (∀ s, s < t → a ≠ rg P I.n 2 + s ∧ a ≠ rg P I.n 4 + s) → σ a = σ0 a) ∧
  (∀ i : Fin I.n, i.val < t →
    σ (rg P I.n 2 + i.val) = (if i ∈ S then 0 else σ0 (rg P I.n 2 + i.val)) ∧
    σ (rg P I.n 4 + i.val) = (if i ∈ S then σ0 22 else σ0 (rg P I.n 4 + i.val))) ∧
  σ 23 = ((g.V.card - cnt S t : ℕ) : ℤ)
def CBc : ℕ := Ex.size (.c 1) + Ex.size (.rd (atE 5 (.v 32))) +
  (St.cost (St.seqs [.wr (atE 4 (.v 32)) (.v 22), .wr (atE 2 (.v 32)) (.c 0),
    .asg 23 (.sub (.v 23) (.c 1))]) + 0 + 2)
def Tcol (n : ℕ) : ℕ := forCost n (Ex.size (.v 21)) CBc + St.cost (.asg 22 (.add (.v 22) (.c 1)))
def CFr (P : Prm) (I : Graph3) (σ0 σ : ℕ → ℤ) : Prop :=
  ∀ a, a ≠ 22 → a ≠ 23 → a ≠ 32 → ¬ (rg P I.n 2 ≤ a ∧ a < rg P I.n 2 + I.n) →
    ¬ (rg P I.n 4 ≤ a ∧ a < rg P I.n 4 + I.n) → σ a = σ0 a
theorem colour_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ)
    (S : Finset (Fin I.n)) (hM : MInv P I W σ0 g NB) (hS5 : IsSet σ0 (rg P I.n 5) I.n S)
    (hSV : S ⊆ g.V) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.A x y) (hc : σ0 22 < I.n) :
    SHT W COLOUR (· = σ0) (fun σ => MInv P I W σ ⟨g.A, g.V \ S, g.Al, g.rep⟩ NB ∧
      σ 22 = σ0 22 + 1 ∧ σ 23 = ((g.V.card - S.card : ℕ) : ℤ) ∧ CFr P I σ0 σ) (Tcol I.n) := by
  have hw := hM.wok
  have hL0 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e2 := rgk P I.n 2
  have e4 := rgk P I.n 4
  have e5 := rgk P I.n 5
  have e21 := rgk P I.n 21
  have hSc : S.card ≤ g.V.card := Finset.card_le_card hSV
  have hVn : g.V.card ≤ I.n := by simpa using Finset.card_le_univ g.V
  refine SHT.seq (SHT.forL (Tb := CBc) I.n (CI P I σ0 g S) (by norm_num) (by simp [Ex.depth])
    (nat_small hw (by nlinarith)) ?_ ?_ ?_ ?_) (SHT.of_wp rfl ?_ le_rfl)
  · rintro σ rfl
    refine ⟨fun a _ h32 _ => by rw [Function.update_of_ne h32], fun i hi => by omega, ?_⟩
    rw [Function.update_of_ne (by norm_num), hM.card, cnt_zero]; simp
  · rintro j σ _ ⟨hag, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hag 21 (by norm_num) (by norm_num) (fun s _ => ⟨by omega, by omega⟩)]; exact hL0.2.2.2.1
  · rintro j σ z ⟨hag, hv, h23⟩
    refine ⟨fun a ha h32 hn => ?_, fun i hi => ?_, ?_⟩
    · rw [Function.update_of_ne h32]; exact hag a ha h32 hn
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hv i hi
    · rw [Function.update_of_ne (by norm_num)]; exact h23
  · intro t ht
    unfold CBc
    apply SHT.ifLe (by simp [Ex.depth]) (by simp [Ex.depth, atE, rgE])
    · rintro σ ⟨⟨hag, _, _⟩, h32⟩
      have hL : Lay P I.n (STEPof P I.n) σ :=
        lay_agree' hL0 (fun a ha => hag a (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩))
      have htS : t ≤ SZ P I.n := by nlinarith
      obtain ⟨ok5, e5'⟩ := atE_spec hL hw 5 32 t (by norm_num) (by norm_num) htS h32
      refine ⟨by simp [Ex.ok]; exact W_ne hw, ?_⟩
      simp only [Ex.ok]; rw [e5']; exact ⟨ok5, by omega⟩
    · apply SHT.of_wp rfl _ le_rfl
      rintro σ ⟨⟨⟨hag, hv, h23⟩, h32⟩, hle⟩
      have hL : Lay P I.n (STEPof P I.n) σ :=
        lay_agree' hL0 (fun a ha => hag a (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩))
      have htS : t ≤ SZ P I.n := by nlinarith
      obtain ⟨ok5, e5'⟩ := atE_spec hL hw 5 32 t (by norm_num) (by norm_num) htS h32
      have htS5 : (⟨t, ht⟩ : Fin I.n) ∈ S := by
        simp only [Ex.eval] at hle
        rw [e5', toNat_nat, hag _ (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩)] at hle
        have := hS5 ⟨t, ht⟩
        simp only at this
        rw [this] at hle
        by_contra hn; rw [if_neg hn] at hle; norm_num at hle
      have hcs := cnt_succ S t ht
      rw [if_pos htS5] at hcs
      have hcl := cnt_le S (t + 1)
      have h22 : σ 22 = σ0 22 := hag 22 (by norm_num) (by norm_num) (fun s _ => ⟨by omega, by omega⟩)
      simp only [St.seqs]
      obtain ⟨ok4, e4'⟩ := atE_spec hL hw 4 32 t (by norm_num) (by norm_num) htS h32
      refine wp_wr_eq (rg P I.n 4 + t) ok4 e4' (by omega) (by simp [Ex.ok]) ?_
      set σ1 := Function.update σ (rg P I.n 4 + t) (Ex.eval σ (.v 22)) with hσ1
      have hL1 : Lay P I.n (STEPof P I.n) σ1 := lay_upd31 hL _ (by omega)
      have h321 : σ1 32 = t := by rw [hσ1, Function.update_of_ne (by omega)]; exact h32
      obtain ⟨ok2, e2'⟩ := atE_spec hL1 hw 2 32 t (by norm_num) (by norm_num) htS h321
      refine wp_wr_eq (rg P I.n 2 + t) ok2 e2' (by omega) (by simp [Ex.ok]) ?_
      set σ2 := Function.update σ1 (rg P I.n 2 + t) (Ex.eval σ1 (.c 0)) with hσ2
      have h232 : σ2 23 = σ 23 := by
        rw [hσ2, Function.update_of_ne (by omega), hσ1, Function.update_of_ne (by omega)]
      have hpos : 1 ≤ g.V.card - cnt S t := by omega
      have hz : Ex.eval σ2 (.sub (.v 23) (.c 1)) = ((g.V.card - cnt S t - 1 : ℕ) : ℤ) := by
        simp only [Ex.eval]
        rw [h232, h23, Nat.cast_sub (show 1 ≤ g.V.card - cnt S t from hpos)]; push_cast; ring
      refine wp_asg_eq (by norm_num) ⟨by simp [Ex.ok], by simp [Ex.ok]; exact W_ne hw,
        int_small hw (g.V.card - cnt S t - 1) hz (by omega)⟩ ?_
      have hv2 : ∀ a, (Function.update σ2 23 (Ex.eval σ2 (.sub (.v 23) (.c 1)))) a =
          if a = 23 then σ 23 - 1 else if a = rg P I.n 2 + t then 0 else
            if a = rg P I.n 4 + t then σ0 22 else σ a := by
        intro a
        simp only [Function.update_apply, Ex.eval, hσ2, hσ1, h232]
        split_ifs <;> first | rfl | omega | (simp_all)
      refine ⟨⟨fun a ha h32' hn => ?_, fun i hi => ?_, ?_⟩, ?_⟩
      · obtain ⟨n1, n2⟩ := hn t (by omega)
        rw [hv2, if_neg ha, if_neg n1, if_neg n2]
        exact hag a ha h32' (fun s hs => hn s (by omega))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · have := i.isLt
          have a1 : rg P I.n 2 + i.val ≠ 23 := by omega
          have a2 : rg P I.n 2 + i.val ≠ rg P I.n 2 + t := by omega
          have a3 : rg P I.n 2 + i.val ≠ rg P I.n 4 + t := by omega
          have b1 : rg P I.n 4 + i.val ≠ 23 := by omega
          have b2 : rg P I.n 4 + i.val ≠ rg P I.n 2 + t := by omega
          have b3 : rg P I.n 4 + i.val ≠ rg P I.n 4 + t := by omega
          rw [hv2, hv2, if_neg a1, if_neg a2, if_neg a3, if_neg b1, if_neg b2, if_neg b3]
          exact hv i hi
        · have hit : i = ⟨t, ht⟩ := Fin.ext hi
          have a1 : rg P I.n 2 + t ≠ 23 := by omega
          have b1 : rg P I.n 4 + t ≠ 23 := by omega
          have b2 : rg P I.n 4 + t ≠ rg P I.n 2 + t := by omega
          have b3 : rg P I.n 4 ≠ rg P I.n 2 := by omega
          rw [hit, hv2, hv2]
          simp [a1, b1, b2, b3, htS5]
      · rw [hv2, if_pos rfl, h23, hcs]
        rw [show g.V.card - (cnt S t + 1) = g.V.card - cnt S t - 1 by omega,
          Nat.cast_sub hpos]; push_cast; ring
      · rw [Function.update_of_ne (by omega), hσ2, Function.update_of_ne (by omega)]; exact h321
    · rintro σ ⟨⟨hag, hv, h23⟩, h32⟩ hnle
      have hL : Lay P I.n (STEPof P I.n) σ :=
        lay_agree' hL0 (fun a ha => hag a (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩))
      have htS : t ≤ SZ P I.n := by nlinarith
      obtain ⟨_, e5'⟩ := atE_spec hL hw 5 32 t (by norm_num) (by norm_num) htS h32
      have htS5 : (⟨t, ht⟩ : Fin I.n) ∉ S := by
        intro hin
        apply hnle
        simp only [Ex.eval]
        rw [e5', toNat_nat, hag _ (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩)]
        have := hS5 ⟨t, ht⟩
        simp only at this
        rw [this, if_pos hin]
      have hcs := cnt_succ S t ht
      rw [if_neg htS5, add_zero] at hcs
      refine ⟨⟨fun a ha h32' hn => hag a ha h32' (fun s hs => hn s (by omega)), fun i hi => ?_, ?_⟩, h32⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hv i hi
        · have hit : i = ⟨t, ht⟩ := Fin.ext hi
          have := i.isLt
          rw [hag _ (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩),
            hag (rg P I.n 4 + i.val) (by omega) (by omega) (fun s _ => ⟨by omega, by omega⟩), hit,
            if_neg htS5, if_neg htS5]
          exact ⟨rfl, rfl⟩
      · rw [h23, hcs]
  · rintro σ ⟨⟨hag, hv, h23⟩, h32⟩
    have h22 : σ 22 = σ0 22 := hag 22 (by norm_num) (by norm_num) (fun s _ => ⟨by omega, by omega⟩)
    obtain ⟨c, hcv⟩ := Int.eq_ofNat_of_zero_le hM.c0
    rw [hcv] at hc
    have hcn : c < I.n := by exact_mod_cast hc
    refine wp_asg_eq (by norm_num) ⟨by simp [Ex.ok], by simp [Ex.ok]; exact W_ne hw,
      int_small hw (c + 1) (by simp only [Ex.eval]; rw [h22, hcv]; push_cast; ring) (by omega)⟩ ?_
    simp only [Ex.eval, h22]
    set σ' := Function.update σ 22 (σ0 22 + 1) with hσ'
    have hfr : CFr P I σ0 σ' := by
      intro a h1 h2 h3 h4 h5
      rw [hσ', Function.update_of_ne h1]
      exact hag a h2 h3 (fun s hs => ⟨by omega, by omega⟩)
    have hr2 : ∀ i : Fin I.n, σ' (rg P I.n 2 + i.val) =
        (if i ∈ S then 0 else σ0 (rg P I.n 2 + i.val)) := by
      intro i; have := i.isLt
      rw [hσ', Function.update_of_ne (by omega)]; exact (hv i i.isLt).1
    have hr4 : ∀ i : Fin I.n, σ' (rg P I.n 4 + i.val) =
        (if i ∈ S then σ0 22 else σ0 (rg P I.n 4 + i.val)) := by
      intro i; have := i.isLt
      rw [hσ', Function.update_of_ne (by omega)]; exact (hv i i.isLt).2
    have e1 := rgk P I.n 1
    have e3 := rgk P I.n 3
    have h22' : σ' 22 = σ0 22 + 1 := by rw [hσ']; simp
    have h23' : σ' 23 = ((g.V.card - S.card : ℕ) : ℤ) := by
      rw [hσ', Function.update_of_ne (by norm_num), h23, cnt_full]
    have hfar : ∀ a, MS0 P I.n a → a ≠ 22 → a ≠ 23 → ¬ (rg P I.n 2 ≤ a ∧ a < rg P I.n 2 + I.n) →
        ¬ (rg P I.n 4 ≤ a ∧ a < rg P I.n 4 + I.n) → σ' a = σ0 a :=
      fun a _ h1 h2 h4 h5 => hfr a h1 h2 (by unfold MS0 at *; omega) h4 h5
    refine ⟨⟨?_, hw, ?_, hM.symm, hM.irr, ?_, ?_, ?_, ?_, hM.repal, hM.adj, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hM.nb0, ?_⟩, h22', h23', hfr⟩
    · exact lay_agree' hL0 (fun a ha => hfr a (by omega) (by omega) (by omega) (by omega) (by omega))
    · intro i j
      have := fin_mul_lt i j
      rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.mat i j
    · intro i; have := i.isLt
      rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.al i
    · intro i
      show σ' _ = if i ∈ g.V \ S then 1 else 0
      rw [hr2 i, hM.vset i]
      by_cases h1 : i ∈ S
      · rw [if_pos h1, if_neg (by simp [h1])]
      · rw [if_neg h1]; simp [Finset.mem_sdiff, h1]
    · intro x hx; exact hM.vsub (Finset.mem_sdiff.mp hx).1
    · intro i; have := i.isLt
      rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.rep i
    · obtain ⟨κ, hκ⟩ := hM.col3
      exact ⟨κ, fun x hx y hy => hκ x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1⟩
    · intro a ha hav b hb hbv hab
      show σ' _ ≠ σ' _
      rw [hr4 a, hr4 b]
      have hav' : a ∈ S ∨ a ∉ g.V := by
        by_cases h : a ∈ S
        · exact Or.inl h
        · exact Or.inr (fun hv' => hav (Finset.mem_sdiff.mpr ⟨hv', h⟩))
      have hbv' : b ∈ S ∨ b ∉ g.V := by
        by_cases h : b ∈ S
        · exact Or.inl h
        · exact Or.inr (fun hv' => hbv (Finset.mem_sdiff.mpr ⟨hv', h⟩))
      rcases hav' with h1 | h1 <;> rcases hbv' with h2 | h2
      · exact absurd hab (hind a h1 b h2)
      · rw [if_pos h1, if_neg (fun h => h2 (hSV h))]
        exact ne_of_gt (hM.colr b hb h2).2
      · rw [if_neg (fun h => h1 (hSV h)), if_pos h2]
        exact ne_of_lt (hM.colr a ha h1).2
      · rw [if_neg (fun h => h1 (hSV h)), if_neg (fun h => h2 (hSV h))]
        exact hM.colp a ha h1 b hb h2 hab
    · intro a ha hav
      show 0 ≤ σ' _ ∧ σ' _ < σ' 22
      rw [hr4 a, h22']
      by_cases h1 : a ∈ S
      · rw [if_pos h1]; exact ⟨hM.c0, by linarith⟩
      · have h1' : a ∉ g.V := fun hv' => hav (Finset.mem_sdiff.mpr ⟨hv', h1⟩)
        rw [if_neg h1]
        obtain ⟨p1, p2⟩ := hM.colr a ha h1'
        exact ⟨p1, by linarith⟩
    · rw [h22']; linarith [hM.c0]
    · rw [h22', hcv]; push_cast; omega
    · rw [h23']; show _ = (((g.V \ S).card : ℕ) : ℤ)
      rw [Finset.card_sdiff_of_subset hSV]
    · rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.nb
    · intro a ha
      have := hM.nb0
      rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.fresh a ha
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
def mA {n : ℕ} (A : Fin n → Fin n → Prop) (u v : Fin n) (i j : Fin n) : Prop :=
  if i = u then (A u j ∨ A v j) else if j = u then (A u i ∨ A v i) else A i j
def mrep {n : ℕ} (rep : Fin n → Fin n) (u v : Fin n) (w : Fin n) : Fin n :=
  if rep w = v then u else rep w
def gM {n : ℕ} (g : GS n) (u v : Fin n) : GS n :=
  ⟨mA g.A u v, g.V.erase v, g.Al.erase v, mrep g.rep u v⟩
theorem mA_symm {n : ℕ} {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i) (u v : Fin n)
    (i j : Fin n) (h : mA A u v i j) : mA A u v j i := by
  unfold mA at *
  by_cases hi : i = u <;> by_cases hj : j = u
  · subst hi; subst hj; simpa using h
  · rw [if_pos hi] at h; rw [if_neg hj, if_pos hi]; exact h
  · rw [if_neg hi, if_pos hj] at h; rw [if_pos hj]; exact h
  · rw [if_neg hi, if_neg hj] at h; rw [if_neg hj, if_neg hi]; exact hs _ _ h
theorem mA_irr {n : ℕ} {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i) (hi : ∀ i, ¬ A i i)
    (u v : Fin n) (huv : ¬ A u v) (i : Fin n) : ¬ mA A u v i i := by
  unfold mA
  by_cases h : i = u
  · subst h; rw [if_pos rfl]; rintro (h | h)
    · exact hi _ h
    · exact huv (hs _ _ h)
  · rw [if_neg h, if_neg h]; exact hi i
theorem mA_lift {n : ℕ} {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i) (hi : ∀ i, ¬ A i i)
    (u v : Fin n) (huv : ¬ A u v) (huv' : u ≠ v) (a b : Fin n) (h : A a b) :
    mA A u v (if a = v then u else a) (if b = v then u else b) := by
  unfold mA
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb; exact absurd h (hi _)
  · rw [if_pos ha, if_neg hb, if_pos rfl]; subst ha; exact Or.inr h
  · rw [if_neg ha, if_pos hb]
    by_cases hau : a = u
    · subst hau; subst hb; exact absurd h huv
    · rw [if_neg hau, if_pos rfl]; subst hb; exact Or.inr (hs _ _ h)
  · rw [if_neg ha, if_neg hb]
    by_cases hau : a = u
    · subst hau; rw [if_pos rfl]; exact Or.inl h
    · rw [if_neg hau]
      by_cases hbu : b = u
      · subst hbu; rw [if_pos rfl]; exact Or.inl (hs _ _ h)
      · rw [if_neg hbu]; exact h
theorem idx_inj {n a b c d : ℕ} (hb : b < n) (hd : d < n) (h : a * n + b = c * n + d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | hac | hac
  · exfalso
    have : (a + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hac
    nlinarith
  · subst hac; omega
  · exfalso
    have : (c + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hac
    nlinarith
theorem mlt {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by nlinarith
def adE (r1 r2 : ℕ) : Ex := .add (.v 30) (.add (.mul (.v r1) (.v 21)) (.v r2))
theorem adE_spec {P : Prm} {n W : ℕ} {σ : ℕ → ℤ} (hL : Lay P n (STEPof P n) σ)
    (hw : WOK P n (STEPof P n) W) (r1 r2 : ℕ) (h1 : 16 ≤ r1) (h2 : 16 ≤ r2) (x y : ℕ)
    (hx : x < n) (hy : y < n) (hσ1 : σ r1 = x) (hσ2 : σ r2 = y) :
    (adE r1 r2).ok W σ ∧ (adE r1 r2).eval σ = ((rg P n 0 + x * n + y : ℕ) : ℤ) := by
  obtain ⟨h21, _, _, h30, _⟩ := lay_vals hL
  have hSN := SZ_le_NB P n (STEPof P n)
  have hNB := NBmax_ge P n (STEPof P n)
  have hS := SZ_ge P n
  have e21 := rgk P n 21
  have hxy : x * n + y < n * n := by nlinarith
  simp only [adE, Ex.ok, Ex.eval, h21, h30, hσ1, hσ2]
  refine ⟨⟨by norm_num, ⟨⟨h1, by norm_num, int_small hw (x * n) (by push_cast; ring) (by omega)⟩,
    h2, int_small hw (x * n + y) (by push_cast; ring) (by omega)⟩,
    int_small hw (rg P n 0 + x * n + y) (by push_cast; ring) (by omega)⟩, by push_cast; ring⟩
theorem b01_abs (p q : Prop) :
    ((if p then (1 : ℤ) else 0) + (if q then 1 else 0)).natAbs ≤ 2 ∧
    ((if p then (1 : ℤ) else 0) * (if q then 1 else 0)).natAbs ≤ 2 ∧
    ((if p then (1 : ℤ) else 0) + (if q then 1 else 0) - (if p then 1 else 0) * (if q then 1 else 0)).natAbs ≤ 2 ∧
    ((if p then (1 : ℤ) else 0) + (if q then 1 else 0) - (if p then 1 else 0) * (if q then 1 else 0)) =
      if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem two_lt {P : Prm} {n STEP W : ℕ} (hw : WOK P n STEP W) : 2 < 2 ^ W :=
  lt_of_le_of_lt (by omega) (nat_small hw (m := 3) (by omega))
def Tv {n : ℕ} (A : Fin n → Fin n → Prop) (u v : Fin n) (j : Fin n) : ℤ :=
  if A u j ∨ A v j then 1 else 0
def M1I (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (g : GS I.n) (u v : Fin I.n) (t : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  (∀ a, a ≠ 32 → (∀ s, s < t → a ≠ rg P I.n 13 + s) → σ a = σ0 a) ∧
    ∀ j : Fin I.n, j.val < t → σ (rg P I.n 13 + j.val) = Tv g.A u v j
def MG1c : ℕ := St.cost (.wr (atE 13 (.v 32)) (orE (rowE 27) (rowE 28)))
theorem mg1_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ) (u v : Fin I.n)
    (hM : MInv P I W σ0 g NB) (h27 : σ0 27 = u.val) (h28 : σ0 28 = v.val) :
    SHT W MG1 (· = σ0) (fun σ => M1I P I σ0 g u v I.n σ ∧ σ 32 = I.n)
      (forCost I.n (Ex.size (.v 21)) MG1c) := by
  have hw := hM.wok
  have hL0 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e1 := rgk P I.n 1
  have e13 := rgk P I.n 13
  have e21 := rgk P I.n 21
  have h2W := two_lt hw
  apply SHT.forL I.n (M1I P I σ0 g u v) (by norm_num) (by simp [Ex.depth]) (nat_small hw (by nlinarith))
  · rintro σ rfl
    exact ⟨fun a ha _ => by rw [Function.update_of_ne ha], fun j hj => by omega⟩
  · rintro j σ _ ⟨hag, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hag 21 (by norm_num) (fun s _ => by omega)]; exact hL0.2.2.2.1
  · rintro j σ z ⟨hag, hv⟩
    refine ⟨fun a ha hn => ?_, fun w hw' => ?_⟩
    · rw [Function.update_of_ne ha]; exact hag a ha hn
    · rw [Function.update_of_ne (by omega)]; exact hv w hw'
  · intro t ht
    apply SHT.of_wp rfl _ le_rfl
    rintro σ ⟨⟨hag, hv⟩, h32⟩
    have hL : Lay P I.n (STEPof P I.n) σ :=
      lay_agree hL0 (fun a ha => hag a (by omega) (fun s _ => by omega))
    have htS : t ≤ SZ P I.n := by nlinarith
    have h27' : σ 27 = u.val := by rw [hag 27 (by norm_num) (fun s _ => by omega)]; exact h27
    have h28' : σ 28 = v.val := by rw [hag 28 (by norm_num) (fun s _ => by omega)]; exact h28
    obtain ⟨ok1, e1'⟩ := atE_spec hL hw 13 32 t (by norm_num) (by norm_num) htS h32
    obtain ⟨oka, ea⟩ := adE_spec hL hw 27 32 (by norm_num) (by norm_num) u.val t u.isLt ht h27' h32
    obtain ⟨okb, eb⟩ := adE_spec hL hw 28 32 (by norm_num) (by norm_num) v.val t v.isLt ht h28' h32
    have hua := mlt u.isLt ht
    have hvb := mlt v.isLt ht
    have ra : Ex.eval σ (rowE 27) = if g.A u ⟨t, ht⟩ then 1 else 0 := by
      show σ (Ex.eval σ (adE 27 32)).toNat = _
      rw [ea, toNat_nat, hag _ (by omega) (fun s _ => by omega)]
      exact hM.mat u ⟨t, ht⟩
    have rb : Ex.eval σ (rowE 28) = if g.A v ⟨t, ht⟩ then 1 else 0 := by
      show σ (Ex.eval σ (adE 28 32)).toNat = _
      rw [eb, toNat_nat, hag _ (by omega) (fun s _ => by omega)]
      exact hM.mat v ⟨t, ht⟩
    have okra : (rowE 27).ok W σ := ⟨oka, by show (16:ℤ) ≤ Ex.eval σ (adE 27 32); rw [ea]; omega⟩
    have okrb : (rowE 28).ok W σ := ⟨okb, by show (16:ℤ) ≤ Ex.eval σ (adE 28 32); rw [eb]; omega⟩
    obtain ⟨q1, q2, q3, q4⟩ := b01_abs (g.A u ⟨t, ht⟩) (g.A v ⟨t, ht⟩)
    refine wp_wr_eq (rg P I.n 13 + t) ok1 e1' (by omega) ?_ ?_
    · simp only [orE, Ex.ok, Ex.eval]
      rw [ra, rb]
      exact ⟨⟨okra, okrb, by omega⟩, ⟨okra, okrb, by omega⟩, by omega⟩
    · have hval : Ex.eval σ (orE (rowE 27) (rowE 28)) = Tv g.A u v ⟨t, ht⟩ := by
        simp only [orE, Ex.eval]; rw [ra, rb, q4]; rfl
      rw [hval]
      refine ⟨⟨fun a ha hn => ?_, fun w hw' => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (hn t (by omega))]
        exact hag a ha (fun s hs => hn s (by omega))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw' | hw'
        · rw [Function.update_of_ne (by omega)]; exact hv w hw'
        · have : w = ⟨t, ht⟩ := Fin.ext hw'
          subst this; simp
      · rw [Function.update_of_ne (by omega)]; exact h32
def M2I (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (g : GS I.n) (u v : Fin I.n) (t : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  (∀ a, a ≠ 32 → (∀ s, s < t → a ≠ rg P I.n 0 + u.val * I.n + s ∧
      a ≠ rg P I.n 0 + s * I.n + u.val) → σ a = σ0 a) ∧
    ∀ j : Fin I.n, j.val < t → σ (rg P I.n 0 + u.val * I.n + j.val) = Tv g.A u v j ∧
      σ (rg P I.n 0 + j.val * I.n + u.val) = Tv g.A u v j
def MG2c : ℕ := St.cost (.seq (.wr (.add (.v 30) (.add (.mul (.v 27) (.v 21)) (.v 32)))
    (.rd (atE 13 (.v 32))))
  (.wr (.add (.v 30) (.add (.mul (.v 32) (.v 21)) (.v 27))) (.rd (atE 13 (.v 32)))))
theorem mg2_sht (P : Prm) (I : Graph3) (W : ℕ) (σ00 σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ)
    (u v : Fin I.n) (hM : MInv P I W σ00 g NB) (h27 : σ00 27 = u.val)
    (h1 : M1I P I σ00 g u v I.n σ0) :
    SHT W MG2 (· = σ0) (fun σ => M2I P I σ0 g u v I.n σ ∧ σ 32 = I.n)
      (forCost I.n (Ex.size (.v 21)) MG2c) := by
  have hw := hM.wok
  have hL00 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e1 := rgk P I.n 1
  have e13 := rgk P I.n 13
  have e21 := rgk P I.n 21
  have hul := u.isLt
  have huu := fin_mul_lt u u
  obtain ⟨hag1, hv1⟩ := h1
  have hL0 : Lay P I.n (STEPof P I.n) σ0 :=
    lay_agree hL00 (fun a ha => hag1 a (by omega) (fun s _ => by omega))
  have h270 : σ0 27 = u.val := by rw [hag1 27 (by norm_num) (fun s _ => by omega)]; exact h27
  apply SHT.forL I.n (M2I P I σ0 g u v) (by norm_num) (by simp [Ex.depth]) (nat_small hw (by nlinarith))
  · rintro σ rfl
    exact ⟨fun a ha _ => by rw [Function.update_of_ne ha], fun j hj => by omega⟩
  · rintro j σ _ ⟨hag, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hag 21 (by norm_num) (fun s _ => ⟨by omega, by omega⟩)]; exact hL0.2.2.2.1
  · rintro j σ z ⟨hag, hv⟩
    refine ⟨fun a ha hn => ?_, fun w hw' => ?_⟩
    · rw [Function.update_of_ne ha]; exact hag a ha hn
    · have := fin_mul_lt u w; have := fin_mul_lt w u
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hv w hw'
  · intro t ht
    apply SHT.of_wp rfl _ le_rfl
    rintro σ ⟨⟨hag, hv⟩, h32⟩
    have hL : Lay P I.n (STEPof P I.n) σ :=
      lay_agree hL0 (fun a ha => hag a (by omega) (fun s _ => ⟨by omega, by omega⟩))
    have htS : t ≤ SZ P I.n := by nlinarith
    have h27' : σ 27 = u.val := by
      rw [hag 27 (by norm_num) (fun s _ => ⟨by omega, by omega⟩)]; exact h270
    have hut := mlt u.isLt ht
    have htu := mlt ht u.isLt
    obtain ⟨ok13, e13'⟩ := atE_spec hL hw 13 32 t (by norm_num) (by norm_num) htS h32
    obtain ⟨oka, ea⟩ := adE_spec hL hw 27 32 (by norm_num) (by norm_num) u.val t u.isLt ht h27' h32
    have hT : σ (rg P I.n 13 + t) = Tv g.A u v ⟨t, ht⟩ := by
      rw [hag _ (by omega) (fun s hs => ⟨by have := mlt u.isLt (show s < I.n by omega); omega,
        by have := mlt (show s < I.n by omega) u.isLt; omega⟩)]; exact hv1 ⟨t, ht⟩ ht
    refine wp_wr_eq (rg P I.n 0 + u.val * I.n + t) oka ea (by omega) ⟨ok13, by rw [e13']; omega⟩ ?_
    set σ1 := Function.update σ (rg P I.n 0 + u.val * I.n + t)
      (Ex.eval σ (.rd (atE 13 (.v 32)))) with hσ1
    have hval : Ex.eval σ (.rd (atE 13 (.v 32))) = Tv g.A u v ⟨t, ht⟩ := by
      simp only [Ex.eval]; rw [e13', toNat_nat, hT]
    have hL1 : Lay P I.n (STEPof P I.n) σ1 := lay_upd31 hL _ (by omega)
    have h321 : σ1 32 = t := by rw [hσ1, Function.update_of_ne (by omega)]; exact h32
    have h271 : σ1 27 = u.val := by rw [hσ1, Function.update_of_ne (by omega)]; exact h27'
    obtain ⟨ok13b, e13b⟩ := atE_spec hL1 hw 13 32 t (by norm_num) (by norm_num) htS h321
    obtain ⟨okb, eb⟩ := adE_spec hL1 hw 32 27 (by norm_num) (by norm_num) t u.val ht u.isLt h321 h271
    have hT1 : σ1 (rg P I.n 13 + t) = Tv g.A u v ⟨t, ht⟩ := by
      rw [hσ1, Function.update_of_ne (by omega)]; exact hT
    refine wp_wr_eq (rg P I.n 0 + t * I.n + u.val) okb eb (by omega) ⟨ok13b, by rw [e13b]; omega⟩ ?_
    have hval1 : Ex.eval σ1 (.rd (atE 13 (.v 32))) = Tv g.A u v ⟨t, ht⟩ := by
      simp only [Ex.eval]; rw [e13b, toNat_nat, hT1]
    rw [hval1]
    rw [hval] at hσ1
    refine ⟨⟨fun a ha hn => ?_, fun w hw' => ?_⟩, ?_⟩
    · obtain ⟨n1, n2⟩ := hn t (by omega)
      rw [Function.update_of_ne n2, hσ1, Function.update_of_ne n1]
      exact hag a ha (fun s hs => hn s (by omega))
    · have hwl := w.isLt
      have huw := fin_mul_lt u w
      have hwu := fin_mul_lt w u
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw' | hw'
      · have d1 : rg P I.n 0 + u.val * I.n + w.val ≠ rg P I.n 0 + u.val * I.n + t := by omega
        have d2 : rg P I.n 0 + u.val * I.n + w.val ≠ rg P I.n 0 + t * I.n + u.val := by
          intro h
          have := idx_inj w.isLt u.isLt (show u.val * I.n + w.val = t * I.n + u.val by omega)
          omega
        have d3 : rg P I.n 0 + w.val * I.n + u.val ≠ rg P I.n 0 + u.val * I.n + t := by
          intro h
          have := idx_inj u.isLt ht (show w.val * I.n + u.val = u.val * I.n + t by omega)
          omega
        have d4 : rg P I.n 0 + w.val * I.n + u.val ≠ rg P I.n 0 + t * I.n + u.val := by
          intro h
          have := idx_inj u.isLt u.isLt (show w.val * I.n + u.val = t * I.n + u.val by omega)
          omega
        rw [Function.update_of_ne d2, hσ1, Function.update_of_ne d1, Function.update_of_ne d4,
          Function.update_of_ne d3]
        exact hv w hw'
      · have hwt : w = ⟨t, ht⟩ := Fin.ext hw'
        subst hwt
        constructor
        · simp only [Function.update_apply, hσ1]
          split_ifs <;> rfl
        · simp
    · rw [Function.update_of_ne (by omega), hσ1, Function.update_of_ne (by omega)]; exact h32
def M4I (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (g : GS I.n) (u v : Fin I.n) (t : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  (∀ a, a ≠ 32 → (∀ s, s < t → a ≠ rg P I.n 3 + s) → σ a = σ0 a) ∧
    ∀ w : Fin I.n, w.val < t → σ (rg P I.n 3 + w.val) = ((mrep g.rep u v w : Fin I.n) : ℕ)
def MG4c : ℕ := Ex.size (.rd (atE 3 (.v 32))) + Ex.size (.v 28) +
  ((Ex.size (.v 28) + Ex.size (.rd (atE 3 (.v 32))) + (St.cost (.wr (atE 3 (.v 32)) (.v 27)) + 0 + 2)) + 0 + 2)
theorem mg4_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (u v : Fin I.n)
    (hL0 : Lay P I.n (STEPof P I.n) σ0) (hw : WOK P I.n (STEPof P I.n) W)
    (hrep : ∀ w : Fin I.n, σ0 (rg P I.n 3 + w.val) = ((g.rep w : Fin I.n) : ℕ))
    (h27 : σ0 27 = u.val) (h28 : σ0 28 = v.val) :
    SHT W MG4 (· = σ0) (fun σ => M4I P I σ0 g u v I.n σ ∧ σ 32 = I.n)
      (forCost I.n (Ex.size (.v 21)) MG4c) := by
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e3 := rgk P I.n 3
  have e21 := rgk P I.n 21
  apply SHT.forL I.n (M4I P I σ0 g u v) (by norm_num) (by simp [Ex.depth]) (nat_small hw (by nlinarith))
  · rintro σ rfl
    exact ⟨fun a ha _ => by rw [Function.update_of_ne ha], fun j hj => by omega⟩
  · rintro j σ _ ⟨hag, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hag 21 (by norm_num) (fun s _ => by omega)]; exact hL0.2.2.2.1
  · rintro j σ z ⟨hag, hv⟩
    refine ⟨fun a ha hn => ?_, fun w hw' => ?_⟩
    · rw [Function.update_of_ne ha]; exact hag a ha hn
    · rw [Function.update_of_ne (by omega)]; exact hv w hw'
  · intro t ht
    have hL' : ∀ σ, M4I P I σ0 g u v t σ → Lay P I.n (STEPof P I.n) σ := fun σ ⟨hag, _⟩ =>
      lay_agree hL0 (fun a ha => hag a (by omega) (fun s _ => by omega))
    have htS : t ≤ SZ P I.n := by nlinarith
    have hrd : ∀ σ, M4I P I σ0 g u v t σ → σ 32 = t →
        σ (rg P I.n 3 + t) = ((g.rep ⟨t, ht⟩ : Fin I.n) : ℕ) := fun σ ⟨hag, _⟩ _ => by
      rw [hag _ (by omega) (fun s _ => by omega)]; exact hrep ⟨t, ht⟩
    apply SHT.ifEq (T1 := St.cost (.wr (atE 3 (.v 32)) (.v 27))) (T2 := 0)
      (by simp [Ex.depth, atE, rgE]) (by simp [Ex.depth])
    · rintro σ ⟨hI, h32⟩
      obtain ⟨ok3, e3'⟩ := atE_spec (hL' σ hI) hw 3 32 t (by norm_num) (by norm_num) htS h32
      exact ⟨⟨ok3, by rw [e3']; omega⟩, by simp [Ex.ok]⟩
    · apply SHT.of_wp rfl _ le_rfl
      rintro σ ⟨⟨hI, h32⟩, heq⟩
      have hL := hL' σ hI
      obtain ⟨hag, hv⟩ := hI
      obtain ⟨ok3, e3'⟩ := atE_spec hL hw 3 32 t (by norm_num) (by norm_num) htS h32
      have h28' : σ 28 = v.val := by rw [hag 28 (by norm_num) (fun s _ => by omega)]; exact h28
      have h27' : σ 27 = u.val := by rw [hag 27 (by norm_num) (fun s _ => by omega)]; exact h27
      have hrv : g.rep ⟨t, ht⟩ = v := by
        simp only [Ex.eval] at heq
        rw [e3', toNat_nat, hrd σ ⟨hag, hv⟩ h32, h28'] at heq
        exact Fin.ext (by exact_mod_cast heq)
      refine wp_wr_eq (rg P I.n 3 + t) ok3 e3' (by omega) (by simp [Ex.ok]) ?_
      simp only [Ex.eval, h27']
      refine ⟨⟨fun a ha hn => ?_, fun w hw' => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (hn t (by omega))]
        exact hag a ha (fun s hs => hn s (by omega))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw' | hw'
        · rw [Function.update_of_ne (by omega)]; exact hv w hw'
        · have : w = ⟨t, ht⟩ := Fin.ext hw'
          subst this; simp [mrep, hrv]
      · rw [Function.update_of_ne (by omega)]; exact h32
    · apply SHT.of_wp rfl _ le_rfl
      rintro σ ⟨⟨hI, h32⟩, hne⟩
      have hL := hL' σ hI
      obtain ⟨hag, hv⟩ := hI
      obtain ⟨_, e3'⟩ := atE_spec hL hw 3 32 t (by norm_num) (by norm_num) htS h32
      have h28' : σ 28 = v.val := by rw [hag 28 (by norm_num) (fun s _ => by omega)]; exact h28
      have hrv : g.rep ⟨t, ht⟩ ≠ v := by
        intro e
        apply hne
        simp only [Ex.eval]
        rw [e3', toNat_nat, hrd σ ⟨hag, hv⟩ h32, h28', e]
      refine ⟨⟨fun a ha hn => hag a ha (fun s hs => hn s (by omega)), fun w hw' => ?_⟩, h32⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw' | hw'
      · exact hv w hw'
      · have : w = ⟨t, ht⟩ := Fin.ext hw'
        subst this
        rw [hrd σ ⟨hag, hv⟩ h32]; simp [mrep, hrv]
def MG3l : List St := [.wr (atE 1 (.v 28)) (.c 0), .wr (atE 2 (.v 28)) (.c 0),
  .asg 23 (.sub (.v 23) (.c 1))]
def Tmg (n : ℕ) : ℕ := forCost n (Ex.size (.v 21)) MG1c + (forCost n (Ex.size (.v 21)) MG2c +
  (St.cost (St.seqs MG3l) + forCost n (Ex.size (.v 21)) MG4c))
def MFr (P : Prm) (I : Graph3) (σ0 σ : ℕ → ℤ) : Prop :=
  ∀ a, a ≠ 23 → a ≠ 32 → (a < rg P I.n 0 ∨ (rg P I.n 4 ≤ a ∧ a < rg P I.n 13) ∨
    rg P I.n 14 ≤ a) → σ a = σ0 a
set_option maxHeartbeats 1000000 in
theorem merge_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ)
    (u v : Fin I.n) (hM : MInv P I W σ0 g NB) (h27 : σ0 27 = u.val) (h28 : σ0 28 = v.val)
    (huv : u ≠ v) (hu : u ∈ g.V) (hv : v ∈ g.V)
    (hid : ∀ κ : Fin I.n → Fin 3, (∀ x ∈ g.V, ∀ y ∈ g.V, g.A x y → κ x ≠ κ y) → κ u = κ v) :
    SHT W MERGE (· = σ0) (fun σ => MInv P I W σ (gM g u v) NB ∧ σ 22 = σ0 22 ∧
      σ 23 = ((g.V.card - 1 : ℕ) : ℤ) ∧ MFr P I σ0 σ) (Tmg I.n) := by
  have hw := hM.wok
  have hL0 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e1 := rgk P I.n 1
  have e2 := rgk P I.n 2
  have e3 := rgk P I.n 3
  have e4 := rgk P I.n 4
  have e5 := rgk P I.n 5
  have e13 := rgk P I.n 13
  have e14 := rgk P I.n 14
  have e21 := rgk P I.n 21
  have hnb0 := hM.nb0
  have hAuv : ¬ g.A u v := by
    intro h
    obtain ⟨κ, hκ⟩ := hM.col3
    exact hκ u hu v hv h (hid κ hκ)
  have hV2 : 2 ≤ g.V.card := by
    have : ({u, v} : Finset (Fin I.n)) ⊆ g.V := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair huv] at this
  refine SHT.seq (mg1_sht P I W σ0 g NB u v hM h27 h28) ?_
  apply SHT.of_forall
  rintro σ1 ⟨h1, _⟩
  refine SHT.seq (mg2_sht P I W σ0 σ1 g NB u v hM h27 h1) ?_
  apply SHT.of_forall
  rintro σ2 ⟨⟨hag2, hv2⟩, _⟩
  obtain ⟨hag1, hv1⟩ := h1
  have f2 : ∀ a, a ≠ 32 → ¬ (rg P I.n 13 ≤ a ∧ a < rg P I.n 13 + I.n) →
      ¬ (rg P I.n 0 ≤ a ∧ a < rg P I.n 0 + I.n * I.n) → σ2 a = σ0 a := by
    intro a ha h13 h0
    rw [hag2 a ha (fun s hs => ⟨fun e => h0 ⟨by omega, by have := mlt u.isLt hs; omega⟩,
      fun e => h0 ⟨by omega, by have := mlt hs u.isLt; omega⟩⟩)]
    exact hag1 a ha (fun s hs => fun e => h13 ⟨by omega, by omega⟩)
  have hL2 : Lay P I.n (STEPof P I.n) σ2 :=
    lay_agree hL0 (fun a ha => f2 a (by omega) (by omega) (by omega))
  have hmat2 : ∀ i j : Fin I.n, σ2 (rg P I.n 0 + i.val * I.n + j.val) =
      if mA g.A u v i j then 1 else 0 := by
    intro i j
    have hij := fin_mul_lt i j
    by_cases hi : i = u
    · rw [hi, (hv2 j j.isLt).1]; unfold Tv
      exact if_congr (by unfold mA; rw [if_pos rfl]) rfl rfl
    · by_cases hj : j = u
      · rw [hj, (hv2 i i.isLt).2]; unfold Tv
        exact if_congr (by unfold mA; rw [if_neg hi, if_pos rfl]) rfl rfl
      · rw [hag2 _ (by omega) (fun s hs => ⟨?_, ?_⟩)]
        · rw [hag1 _ (by omega) (fun s _ => by omega), hM.mat i j]
          exact if_congr (by unfold mA; rw [if_neg hi, if_neg hj]) rfl rfl
        · intro e
          have := idx_inj j.isLt hs (show i.val * I.n + j.val = u.val * I.n + s by omega)
          exact hi (Fin.ext this.1)
        · intro e
          have := idx_inj j.isLt u.isLt (show i.val * I.n + j.val = s * I.n + u.val by omega)
          exact hj (Fin.ext this.2)
  refine SHT.seq (SHT.of_wp (s := St.seqs MG3l) rfl (Q := fun σ => σ = Function.update
    (Function.update (Function.update σ2 (rg P I.n 1 + v.val) 0) (rg P I.n 2 + v.val) 0) 23
    (σ2 23 - 1)) ?_ le_rfl) ?_
  · intro σ hσ; rw [hσ]
    simp only [MG3l, St.seqs]
    have h28' : σ2 28 = v.val := by rw [f2 28 (by norm_num) (by omega) (by omega)]; exact h28
    have hvS : v.val ≤ SZ P I.n := by have := v.isLt; nlinarith
    obtain ⟨ok1, e1'⟩ := atE_spec hL2 hw 1 28 v.val (by norm_num) (by norm_num) hvS h28'
    refine wp_wr_eq (rg P I.n 1 + v.val) ok1 e1' (by omega) (by simp [Ex.ok]) ?_
    have hL3 := lay_upd31 hL2 (Ex.eval σ2 (.c 0)) (show 31 ≤ rg P I.n 1 + v.val by omega)
    have h283 : (Function.update σ2 (rg P I.n 1 + v.val) (Ex.eval σ2 (.c 0))) 28 = v.val := by
      rw [Function.update_of_ne (by omega)]; exact h28'
    obtain ⟨ok2, e2'⟩ := atE_spec hL3 hw 2 28 v.val (by norm_num) (by norm_num) hvS h283
    refine wp_wr_eq (rg P I.n 2 + v.val) ok2 e2' (by omega) (by simp [Ex.ok]) ?_
    have h23 : σ2 23 = g.V.card := by rw [f2 23 (by norm_num) (by omega) (by omega)]; exact hM.card
    refine wp_asg_eq (by norm_num) ⟨by simp [Ex.ok], by simp [Ex.ok]; exact W_ne hw,
      int_small hw (g.V.card - 1) ?_ ?_⟩ ?_
    · simp only [Ex.eval, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), h23, Nat.cast_sub (by omega)]; push_cast; ring
    · have : g.V.card ≤ I.n := by simpa using Finset.card_le_univ g.V
      omega
    · simp only [Ex.eval, Function.update_apply]
      rw [if_neg (show (23 : ℕ) ≠ rg P I.n 2 + v.val by omega),
        if_neg (show (23 : ℕ) ≠ rg P I.n 1 + v.val by omega)]
  apply SHT.of_forall
  rintro σ3 rfl
  set σ3 := Function.update (Function.update (Function.update σ2 (rg P I.n 1 + v.val) 0)
    (rg P I.n 2 + v.val) 0) 23 (σ2 23 - 1) with hσ3
  have f3 : ∀ a, a ≠ 23 → a ≠ rg P I.n 1 + v.val → a ≠ rg P I.n 2 + v.val → σ3 a = σ2 a := by
    intro a h1 h2 h3
    rw [hσ3, Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]
  have hL3 : Lay P I.n (STEPof P I.n) σ3 :=
    lay_agree' hL2 (fun a ha => f3 a (by omega) (by omega) (by omega))
  have hrep3 : ∀ w : Fin I.n, σ3 (rg P I.n 3 + w.val) = ((g.rep w : Fin I.n) : ℕ) := by
    intro w; have := w.isLt
    rw [f3 _ (by omega) (by omega) (by omega), f2 _ (by omega) (by omega) (by omega)]; exact hM.rep w
  have h273 : σ3 27 = u.val := by
    rw [f3 _ (by omega) (by omega) (by omega), f2 _ (by omega) (by omega) (by omega)]; exact h27
  have h283 : σ3 28 = v.val := by
    rw [f3 _ (by omega) (by omega) (by omega), f2 _ (by omega) (by omega) (by omega)]; exact h28
  refine (mg4_sht P I W σ3 g u v hL3 hw hrep3 h273 h283).mono (fun _ h => h) ?_ le_rfl
  rintro σ ⟨⟨hag4, hv4⟩, _⟩
  have f4 : ∀ a, a ≠ 32 → ¬ (rg P I.n 3 ≤ a ∧ a < rg P I.n 3 + I.n) → σ a = σ3 a :=
    fun a ha h3 => hag4 a ha (fun s hs e => h3 ⟨by omega, by omega⟩)
  have hfr : MFr P I σ0 σ := by
    intro a h23 h32 ha
    rw [f4 a h32 (by omega), f3 a h23 (by omega) (by omega), f2 a h32 (by omega) (by omega)]
  have hS4 : ∀ a, (rg P I.n 4 ≤ a ∧ a < rg P I.n 5) ∨ a = 22 ∨ a = 24 ∨ NB ≤ a → σ a = σ0 a :=
    fun a ha => hfr a (by omega) (by omega) (by omega)
  have hal : ∀ i : Fin I.n, σ (rg P I.n 1 + i.val) = if i = v then 0 else σ0 (rg P I.n 1 + i.val) := by
    intro i; have := i.isLt
    rw [f4 _ (by omega) (by omega)]
    by_cases h : i = v
    · subst h; rw [if_pos rfl, hσ3, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simp
    · rw [if_neg h, f3 _ (by omega) (fun e => h (Fin.ext (by omega))) (by omega),
        f2 _ (by omega) (by omega) (by omega)]
  have hvs : ∀ i : Fin I.n, σ (rg P I.n 2 + i.val) = if i = v then 0 else σ0 (rg P I.n 2 + i.val) := by
    intro i; have := i.isLt
    rw [f4 _ (by omega) (by omega)]
    by_cases h : i = v
    · subst h; rw [if_pos rfl, hσ3, Function.update_of_ne (by omega)]; simp
    · rw [if_neg h, f3 _ (by omega) (by omega) (fun e => h (Fin.ext (by omega))),
        f2 _ (by omega) (by omega) (by omega)]
  have h23 : σ 23 = ((g.V.card - 1 : ℕ) : ℤ) := by
    rw [f4 _ (by omega) (by omega), hσ3, Function.update_self, f2 23 (by omega) (by omega) (by omega),
      hM.card, Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨⟨?_, hw, ?_, mA_symm hM.symm u v, mA_irr hM.symm hM.irr u v hAuv, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnb0, ?_⟩, hS4 22 (by omega), h23, hfr⟩
  · exact lay_agree' hL0 (fun a ha => hfr a (by omega) (by omega) (by omega))
  · intro i j
    have hij := fin_mul_lt i j
    rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega)]; exact hmat2 i j
  · intro i
    show σ _ = if i ∈ g.Al.erase v then 1 else 0
    rw [hal i]
    by_cases h : i = v
    · rw [if_pos h]; simp [h]
    · rw [if_neg h, hM.al i]; simp [h]
  · intro i
    show σ _ = if i ∈ g.V.erase v then 1 else 0
    rw [hvs i]
    by_cases h : i = v
    · rw [if_pos h]; simp [h]
    · rw [if_neg h, hM.vset i]; simp [h]
  · exact Finset.erase_subset_erase v hM.vsub
  · intro w; exact hv4 w w.isLt
  · intro w
    show mrep g.rep u v w ∈ g.Al.erase v
    unfold mrep
    by_cases h : g.rep w = v
    · rw [if_pos h]; exact Finset.mem_erase.mpr ⟨huv, hM.vsub hu⟩
    · rw [if_neg h]; exact Finset.mem_erase.mpr ⟨h, hM.repal w⟩
  · intro x y hxy
    exact mA_lift hM.symm hM.irr u v hAuv huv _ _ (hM.adj x y hxy)
  · obtain ⟨κ, hκ⟩ := hM.col3
    have hκuv := hid κ hκ
    refine ⟨κ, fun x hx y hy hxy => ?_⟩
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    unfold gM mA at hxy
    simp only at hxy
    by_cases hxu : x = u
    · subst hxu
      rw [if_pos rfl] at hxy
      by_cases hyu : y = x
      · subst hyu; rcases hxy with h | h
        · exact absurd h (hM.irr _)
        · exact absurd (hM.symm _ _ h) hAuv
      · rcases hxy with h | h
        · exact hκ _ hx'.2 y hy'.2 h
        · rw [hκuv]; exact hκ v hv y hy'.2 h
    · rw [if_neg hxu] at hxy
      by_cases hyu : y = u
      · subst hyu
        rw [if_pos rfl] at hxy
        rcases hxy with h | h
        · exact hκ x hx'.2 y hy'.2 (hM.symm _ _ h)
        · rw [hκuv]; exact hκ x hx'.2 v hv (hM.symm _ _ h)
      · rw [if_neg hyu] at hxy
        exact hκ x hx'.2 y hy'.2 hxy
  · intro a ha hav b hb hbv hab
    have ha' := Finset.mem_erase.mp ha
    have hb' := Finset.mem_erase.mp hb
    have hav' : a ∉ g.V := fun h => hav (Finset.mem_erase.mpr ⟨ha'.1, h⟩)
    have hbv' : b ∉ g.V := fun h => hbv (Finset.mem_erase.mpr ⟨hb'.1, h⟩)
    have hau : a ≠ u := fun e => hav' (e ▸ hu)
    have hbu : b ≠ u := fun e => hbv' (e ▸ hu)
    have hab' : g.A a b := by
      unfold gM mA at hab; simp only at hab; rw [if_neg hau, if_neg hbu] at hab; exact hab
    have := a.isLt; have := b.isLt
    rw [hS4 _ (Or.inl ⟨by omega, by omega⟩), hS4 (rg P I.n 4 + b.val) (Or.inl ⟨by omega, by omega⟩)]
    exact hM.colp a ha'.2 hav' b hb'.2 hbv' hab'
  · intro a ha hav
    have ha' := Finset.mem_erase.mp ha
    have hav' : a ∉ g.V := fun h => hav (Finset.mem_erase.mpr ⟨ha'.1, h⟩)
    have := a.isLt
    rw [hS4 _ (Or.inl ⟨by omega, by omega⟩), hS4 22 (by omega)]
    exact hM.colr a ha'.2 hav'
  · rw [hS4 22 (by omega)]; exact hM.c0
  · rw [hS4 22 (by omega)]; exact hM.cn
  · rw [h23]; show _ = (((g.V.erase v).card : ℕ) : ℤ)
    rw [Finset.card_erase_of_mem hv]
  · rw [hS4 24 (by omega)]; exact hM.nb
  · intro a ha
    rw [hS4 a (by omega)]; exact hM.fresh a ha
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
theorem pot_inv16 (P : Prm) (n j : ℕ) : Inv16 (pot P n j) := by
  intro r r' hA; unfold pot Hp; rw [hA 22 (by norm_num), hA 23 (by norm_num)]
theorem CB_inv16 (P : Prm) (n : ℕ) : Inv16 (fun σ => ind (CBp P n σ)) := by
  intro r r' hA; show ind (CBp P n r) = ind (CBp P n r'); unfold CBp; rw [hA 22 (by norm_num)]
theorem pot_upd (P : Prm) (n j : ℕ) (σ : ℕ → ℤ) (z : ℤ) : pot P n j (Function.update σ 31 z) = pot P n j σ := by
  unfold pot Hp
  rw [Function.update_of_ne (show (22 : ℕ) ≠ 31 by norm_num), Function.update_of_ne (show (23 : ℕ) ≠ 31 by norm_num)]
theorem Big_iff (P : Prm) (n : ℕ) (V : Finset (Fin n)) (r r' : ℕ → ℤ) (hA : A16 r r') :
    Big P n V r → Big P n V r' := by
  have h81 := rg0_ge P n
  have e5 := rgk P n 5
  rintro (h | ⟨S, hS, hc⟩)
  · left; rw [← hA 26 (by norm_num)]; exact h
  · right; exact ⟨S, fun i => by rw [← hA _ (by omega)]; exact hS i, hc⟩
theorem Big_inv16 (P : Prm) (n : ℕ) (V : Finset (Fin n)) (c : ℝ) :
    Inv16 (fun σ => (if Big P n V σ then (1 : ℝ) else 0) + c) := by
  intro r r' hA
  have h : Big P n V r ↔ Big P n V r' := ⟨Big_iff P n V r r' hA, Big_iff P n V r' r hA.symm⟩
  show (if Big P n V r then (1 : ℝ) else 0) + c = (if Big P n V r' then (1 : ℝ) else 0) + c
  rw [if_congr h rfl rfl]
theorem g1_inv16 (P : Prm) (n : ℕ) (V : Finset (Fin n)) (p : Prop) (c : ℝ) :
    Inv16 (fun σ => (if p then ind (Big P n V σ) else 0) - c) := by
  intro r r' hA
  have h : Big P n V r ↔ Big P n V r' := ⟨Big_iff P n V r r' hA, Big_iff P n V r' r hA.symm⟩
  show (if p then ind (Big P n V r) else 0) - c = (if p then ind (Big P n V r') else 0) - c
  unfold ind; rw [if_congr h rfl rfl]
theorem fpost_minv {P : Prm} {I : Graph3} {W : ℕ} {σ0 σ1 : ℕ → ℤ} {g : GS I.n} {NB : ℕ}
    (hM : MInv P I W σ0 g NB) (hn3 : 3 ≤ I.n)
    (hF : FPost P I.n (STEPof P I.n) g.A g.V NB σ0 σ1) :
    ∃ NB' : ℕ, MInv P I W σ1 g NB' ∧ NB ≤ NB' ∧ NB' ≤ NB + (2 * I.n + 3) * STEPof P I.n ∧
      σ1 31 = σ0 31 := by
  obtain ⟨NB', h24, hle1, hle2, hfr⟩ := hF.nb
  have h234 := rg0_ge3 P I.n hn3
  have e5 := rgk P I.n 5
  have e20 := rgk P I.n 20
  have e21 := rgk P I.n 21
  have hnb0 := hM.nb0
  refine ⟨NB', MInv_agree hM hle1 h24 hfr (fun a ha => hF.frame a ?_ ?_), hle1, hle2,
    hF.frame 31 (by norm_num) (by unfold FX; omega)⟩
  · unfold MS0 at ha; omega
  · unfold FX; unfold MS0 at ha; omega
theorem fpre_of {P : Prm} {I : Graph3} {W : ℕ} {σ0 : ℕ → ℤ} {g : GS I.n} {NB : ℕ}
    (hM : MInv P I W σ0 g NB) (hne : g.V.Nonempty)
    (hnb : NB + (2 * I.n + 3) * STEPof P I.n ≤ NBmax P I.n (STEPof P I.n)) :
    FPre P W I.n (STEPof P I.n) g.A g.V NB σ0 :=
  ⟨hM.lay, stepok P I.n, hM.wok, hM.symm, hM.irr, hM.mat, hM.vset, hne, hM.col3, hM.nb, hM.nb0, hnb,
    hM.fresh⟩
def Tproc (n : ℕ) : ℕ := Ex.size (.v 26) + Ex.size (.c 1) + (Tcol n + Tmg n + 2)
theorem proc_sht (P : Prm) (hP : Ok P) (I : Graph3) (W : ℕ) (j : ℕ) (hj : j < I.n)
    (σ0 σ1 : ℕ → ℤ) (g : GS I.n) (NB : ℕ) (hn3 : 3 ≤ I.n) (hM : MInv P I W σ0 g NB)
    (hcard : g.V.card ≤ I.n - j) (h22 : σ0 22 ≤ j)
    (hNB : NB ≤ rg P I.n 21 + j * ((2 * I.n + 3) * STEPof P I.n)) (h31 : σ0 31 = j)
    (hF : FPost P I.n (STEPof P I.n) g.A g.V NB σ0 σ1) :
    SHT W PROC (· = σ1) (fun σ => (LI P I W (j + 1) σ ∧ σ 31 = j) ∧
      (Hp P I.n σ0 → Big P I.n g.V σ1 → Hp P I.n σ)) (Tproc I.n) := by
  obtain ⟨NB', hM1, hle1, hle2, h311⟩ := fpost_minv hM hn3 hF
  have hw := hM.wok
  have h81 := rg0_ge P I.n
  have e2 := rgk P I.n 2
  have e4 := rgk P I.n 4
  have e5 := rgk P I.n 5
  have e21 := rgk P I.n 21
  have h221 : σ1 22 = σ0 22 := hF.frame 22 (by norm_num) (by unfold FX; have := hM.nb0; omega)
  have h231 : σ1 23 = σ0 23 := hF.frame 23 (by norm_num) (by unfold FX; have := hM.nb0; omega)
  have hNB' : NB' ≤ rg P I.n 21 + (j + 1) * ((2 * I.n + 3) * STEPof P I.n) := by
    have : (j + 1) * ((2 * I.n + 3) * STEPof P I.n) = j * ((2 * I.n + 3) * STEPof P I.n) +
      (2 * I.n + 3) * STEPof P I.n := by ring
    omega
  have hres := hF.res
  unfold Tproc PROC
  apply SHT.ite (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ hσ => ⟨by simp [Ex.ok], by simp [Ex.ok]; exact W_ne hw⟩)
  · apply SHT.of_forall
    rintro σ1' ⟨hσ, hle⟩
    rw [hσ] at hle ⊢
    simp only [Ex.eval] at hle
    rcases hres with ⟨h26, S, hS5, hSne, hSV, hind⟩ | ⟨h26, _⟩
    · refine (colour_sht P I W σ1 g NB' S hM1 hS5 hSV hind (by rw [h221]; omega)).mono
        (fun σ h => h) ?_ le_rfl
      rintro σ ⟨hM', h22', h23', hfr⟩
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hSc : S.card ≤ g.V.card := Finset.card_le_card hSV
      refine ⟨⟨⟨hn3, _, NB', hM', ?_, ?_, hNB'⟩, ?_⟩, ?_⟩
      · show (g.V \ S).card ≤ _
        rw [Finset.card_sdiff_of_subset hSV]; omega
      · rw [h22', h221]; omega
      · rw [hfr 31 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega), h311, h31]
      · intro hH hB
        rcases hB with hB | ⟨S', hS', hc⟩
        · rw [h26] at hB; norm_num at hB
        · have := IsSet_unique hS5 hS'
          rw [← this] at hc
          obtain ⟨c, hcv⟩ := Int.eq_ofNat_of_zero_le hM.c0
          exact H_colour P hP I.n (by omega) σ0 σ c g.V.card S.card hH hcv hM.card
            (by rw [h22', h221, hcv]; push_cast; ring) h23' hSc (by omega) hc
    · rw [h26] at hle; norm_num at hle
  · apply SHT.of_forall
    rintro σ1' ⟨hσ, hle⟩
    rw [hσ] at hle ⊢
    simp only [Ex.eval] at hle
    rcases hres with ⟨h26, _⟩ | ⟨h26, u, v, h27, h28, huv, hu, hv, hid⟩
    · rw [h26] at hle; norm_num at hle
    · refine (merge_sht P I W σ1 g NB' u v hM1 h27 h28 huv hu hv hid).mono
        (fun σ h => h) ?_ le_rfl
      rintro σ ⟨hM', h22', h23', hfr⟩
      have hV2 : 1 ≤ g.V.card := Finset.card_pos.mpr ⟨u, hu⟩
      refine ⟨⟨⟨hn3, _, NB', hM', ?_, ?_, hNB'⟩, ?_⟩, ?_⟩
      · show (g.V.erase v).card ≤ _
        rw [Finset.card_erase_of_mem hv]; omega
      · rw [h22', h221]; omega
      · rw [hfr 31 (by norm_num) (by norm_num) (by omega), h311, h31]
      · intro hH _
        refine H_merge P I.n σ0 σ hH (by rw [h22', h221]) ?_
        rw [h23', hM.card]; omega
def Tbody (P : Prm) (n : ℕ) : ℕ := Ex.size (.c 1) + Ex.size (.v 23) + ((TF P n + Tproc n) + 0 + 2)
theorem fbranch (P : Prm) (hP : Ok P) (I : Graph3) (W : ℕ) (j : ℕ) (hj : j < I.n) (σ0 : ℕ → ℤ)
    (hLI : LI P I W j σ0) (h31 : σ0 31 = j) (h23 : 1 ≤ σ0 23) :
    PSHT W (.seq (FINDIS P) (.st PROC)) (· = σ0) (fun σ => LI P I W (j + 1) σ ∧ σ 31 = j)
      (pot P I.n (j + 1)) (pot P I.n j) (KF P I.n + 0) (TF P I.n + Tproc I.n) := by
  obtain ⟨hn3, g, NB, hM, hcard, h22, hNB⟩ := hLI
  have hne : g.V.Nonempty := by
    rw [← Finset.card_pos]; have := hM.card; omega
  have hnb : NB + (2 * I.n + 3) * STEPof P I.n ≤ NBmax P I.n (STEPof P I.n) := by
    unfold NBmax
    have e : (I.n * (2 * I.n + 3) + 1) * STEPof P I.n =
      I.n * ((2 * I.n + 3) * STEPof P I.n) + STEPof P I.n := by ring
    have : (j + 1) * ((2 * I.n + 3) * STEPof P I.n) ≤ I.n * ((2 * I.n + 3) * STEPof P I.n) :=
      Nat.mul_le_mul_right _ hj
    have e2 : (j + 1) * ((2 * I.n + 3) * STEPof P I.n) = j * ((2 * I.n + 3) * STEPof P I.n) +
      (2 * I.n + 3) * STEPof P I.n := by ring
    omega
  have hF := findis_spec P hP W I.n (STEPof P I.n) NB g.A g.V σ0 (fpre_of hM hne hnb)
  set c' : ℝ := ((I.n - (j + 1) : ℕ) : ℝ) * eps I.n with hc'
  have heps : 0 ≤ eps I.n := by unfold eps; positivity
  have hc0 : 0 ≤ c' := by positivity
  have hnj : ((I.n - j : ℕ) : ℝ) = ((I.n - (j + 1) : ℕ) : ℝ) + 1 := by
    rw [show I.n - j = I.n - (j + 1) + 1 by omega]; push_cast; ring
  have hFIND : PSHT W (FINDIS P) (· = σ0) (FPost P I.n (STEPof P I.n) g.A g.V NB σ0)
      (fun σ1 => (if Hp P I.n σ0 then ind (Big P I.n g.V σ1) else 0) - c')
      (fun _ => pot P I.n j σ0) (KF P I.n) (TF P I.n) := by
    by_cases hH : Hp P I.n σ0
    · have h := PSHT_shift hF (-c')
      refine h.mono (fun _ h => h) (fun _ h => h) (Big_inv16 P I.n g.V (-c'))
        (g1_inv16 P I.n g.V _ c') (Inv16.const _) (Inv16.const _) ?_ ?_ le_rfl le_rfl
      · intro σ _
        show (if Big P I.n g.V σ then (1 : ℝ) else 0) + -c' ≤ (if Hp P I.n σ0 then ind (Big P I.n g.V σ) else 0) - c'
        rw [if_pos hH]; unfold ind; linarith
      · intro σ _
        show pot P I.n j σ0 ≤ (1 - (1 / 2 : ℝ) ^ (I.n + 2)) + -c'
        unfold pot; rw [ind_pos hH, hnj, hc']; unfold eps; linarith
    · have h := PSHT_const hF (-c')
      refine h.mono (fun _ h => h) (fun _ h => h) (Inv16.const _)
        (g1_inv16 P I.n g.V _ c') (Inv16.const _) (Inv16.const _) ?_ ?_ le_rfl le_rfl
      · intro σ _
        show -c' ≤ (if Hp P I.n σ0 then ind (Big P I.n g.V σ) else 0) - c'
        rw [if_neg hH]; linarith
      · intro σ _
        show pot P I.n j σ0 ≤ -c'
        unfold pot; rw [ind_neg hH, hnj, hc']; nlinarith
  have hPROC : PSHT W (.st PROC) (FPost P I.n (STEPof P I.n) g.A g.V NB σ0)
      (fun σ => LI P I W (j + 1) σ ∧ σ 31 = j) (pot P I.n (j + 1))
      (fun σ1 => (if Hp P I.n σ0 then ind (Big P I.n g.V σ1) else 0) - c') 0 (Tproc I.n) := by
    apply PSHT.st _ (pot_inv16 P I.n (j + 1)) (g1_inv16 P I.n g.V _ c')
    intro σ1 hσ1
    refine (proc_sht P hP I W j hj σ0 σ1 g NB hn3 hM hcard h22 hNB h31 hσ1).mono (fun _ h => h)
      ?_ le_rfl
    rintro σ ⟨hQ, himp⟩
    refine ⟨hQ, ?_⟩
    unfold pot
    rw [← hc']
    by_cases hH : Hp P I.n σ0
    · rw [if_pos hH]
      by_cases hB : Big P I.n g.V σ1
      · rw [ind_pos hB, ind_pos (himp hH hB)]
      · rw [ind_neg hB]; linarith [ind_nonneg (Hp P I.n σ)]
    · rw [if_neg hH]; linarith [ind_nonneg (Hp P I.n σ)]
  refine (PSHT.seq hFIND hPROC).mono (fun _ h => h) (fun _ h => h) (pot_inv16 P I.n (j + 1))
    (pot_inv16 P I.n (j + 1)) (Inv16.const _) (pot_inv16 P I.n j) (fun _ _ => le_rfl) ?_ le_rfl le_rfl
  intro σ hσ; subst hσ; exact le_rfl
theorem LI_skip (P : Prm) (I : Graph3) (W : ℕ) (j : ℕ) (σ : ℕ → ℤ) (h : LI P I W j σ)
    (h23 : σ 23 = 0) : LI P I W (j + 1) σ := by
  obtain ⟨hn3, g, NB, hM, _, h22, hNB⟩ := h
  refine ⟨hn3, g, NB, hM, ?_, by omega, ?_⟩
  · have := hM.card; rw [h23] at this; omega
  · have : j * ((2 * I.n + 3) * STEPof P I.n) ≤ (j + 1) * ((2 * I.n + 3) * STEPof P I.n) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
theorem body_psht (P : Prm) (hP : Ok P) (I : Graph3) (W : ℕ) (j : ℕ) (hj : j < I.n) :
    PSHT W (BODY P) (fun σ => LI P I W j σ ∧ σ 31 = j) (fun σ => LI P I W (j + 1) σ ∧ σ 31 = j)
      (pot P I.n (j + 1)) (pot P I.n j) (KF P I.n + 0) (Tbody P I.n) := by
  unfold BODY Tbody
  apply PSHT.ite (T1 := TF P I.n + Tproc I.n) (T2 := 0) (pot_inv16 P I.n j) (by simp [Ex.depth]) (by simp [Ex.depth])
  · rintro σ ⟨⟨_, g, NB, hM, _⟩, _⟩
    exact ⟨by simp [Ex.ok]; exact W_ne hM.wok, by simp [Ex.ok]⟩
  · apply PSHT_of_forall
    rintro σ0 ⟨⟨hLI, h31⟩, hle⟩
    simp only [Ex.eval] at hle
    exact fbranch P hP I W j hj σ0 hLI h31 hle
  · have h : PSHT W (.st .skip) (fun σ => (LI P I W j σ ∧ σ 31 = j) ∧ ¬ (Ex.c 1).eval σ ≤ (Ex.v 23).eval σ)
        (fun σ => LI P I W (j + 1) σ ∧ σ 31 = j) (pot P I.n (j + 1)) (pot P I.n j) 0 0 := by
      apply PSHT.st _ (pot_inv16 P I.n (j + 1)) (pot_inv16 P I.n j)
      rintro σ0 ⟨⟨hLI, h31⟩, hle⟩
      simp only [Ex.eval] at hle
      refine (SHT.skip _).mono (fun σ h => h) ?_ le_rfl
      intro σ hσ; rw [hσ]
      have h23 : σ0 23 = 0 := by
        obtain ⟨_, g, NB, hM, _⟩ := hLI
        have := hM.card; omega
      refine ⟨⟨LI_skip P I W j σ0 hLI h23, h31⟩, ?_⟩
      unfold pot
      have heps : 0 ≤ eps I.n := by unfold eps; positivity
      have : ((I.n - (j + 1) : ℕ) : ℝ) ≤ ((I.n - j : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    exact h.mono (fun _ h => h) (fun _ h => h) (pot_inv16 P I.n (j + 1)) (pot_inv16 P I.n (j + 1))
      (pot_inv16 P I.n j) (pot_inv16 P I.n j) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by omega) le_rfl
def Tloop (P : Prm) (n : ℕ) : ℕ := forCost n (Ex.size (.v 21)) (Tbody P n)
theorem loop_psht (P : Prm) (hP : Ok P) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    PSHT W (LOOP P) (fun σ => MI0 P I W σ ∧ ¬ (Ex.v 21).eval σ ≤ (Ex.c 2).eval σ)
      (fun σ => FinI P I W σ) (fun σ => ind (CBp P I.n σ)) (fun _ => 1 - I.n * eps I.n)
      (I.n * (KF P I.n + 0)) (Tloop P I.n) := by
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hl := PSHT.forL (W := W) (i := 31) (hi := .v 21) (body := BODY P)
    (P := fun σ => MI0 P I W σ ∧ ¬ (Ex.v 21).eval σ ≤ (Ex.c 2).eval σ) I.n (LI P I W)
    (pot P I.n) (Kb := KF P I.n + 0) (Tb := Tbody P I.n) (by norm_num) (by simp [Ex.depth])
    (nat_small hw (by nlinarith [SZ_ge P I.n]))
    (fun σ ⟨h0, hn⟩ => by
      have hn' : 3 ≤ I.n := by
        simp only [Ex.eval] at hn; rw [h0.1.lay.2.2.2.1] at hn; omega
      refine ⟨hn', g0 I, rg P I.n 21, MInv_upd h0.1 31 0 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
      · simp [g0]
      · simp [Function.update_apply, h0.2.1]
      · omega)
    (fun j σ _ ⟨_, g, NB, hM, _⟩ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact hM.lay.2.2.2.1⟩)
    (fun j σ z ⟨hn3, g, NB, hM, h1, h2, h3⟩ => ⟨hn3, g, NB, MInv_upd hM 31 z (by norm_num) (by norm_num),
      h1, by rw [Function.update_of_ne (by norm_num)]; exact h2, h3⟩)
    (fun j => pot_inv16 P I.n j) (fun j σ z => pot_upd P I.n j σ z)
    (fun j hj => body_psht P hP I W j hj)
  refine hl.mono (fun _ h => h) ?_ (pot_inv16 P I.n I.n) (CB_inv16 P I.n) (pot_inv16 P I.n 0)
    (Inv16.const _) ?_ ?_ le_rfl le_rfl
  · rintro σ ⟨⟨_, g, NB, hM, hc, _⟩, _⟩
    exact ⟨g, NB, hM, Finset.card_eq_zero.mp (by omega)⟩
  · rintro σ ⟨⟨hn3, g, NB, hM, _⟩, _⟩
    unfold pot
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
    by_cases hH : Hp P I.n σ
    · rw [ind_pos hH, ind_pos (H_CB P hP I.n (by omega) σ hM.c0 hH)]
    · rw [ind_neg hH]; exact ind_nonneg _
  · rintro σ ⟨h0, _⟩
    unfold pot
    rw [ind_pos (H_init P I.n σ h0.2.1 h0.2.2)]
    simp
def Ttriv (n : ℕ) : ℕ := forCost n (Ex.size (.v 21)) (St.cost (.seq (.wr (atE 2 (.v 32)) (.c 0))
  (.wr (atE 4 (.v 32)) (.v 32)))) + TRIVB.cost
def Tite (P : Prm) (n : ℕ) : ℕ := Ex.size (.v 21) + Ex.size (.c 2) + (Ttriv n + Tloop P n + 2)
theorem ite_psht (P : Prm) (hP : Ok P) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    PSHT W (.ite (.v 21) (.c 2) (.st TRIV) (LOOP P)) (MI0 P I W) (fun σ => FinI P I W σ)
      (fun σ => ind (CBp P I.n σ)) (fun _ => 1 - I.n * eps I.n) (I.n * (KF P I.n + 0)) (Tite P I.n) := by
  have heps : 0 ≤ eps I.n := by unfold eps; positivity
  unfold Tite
  apply PSHT.ite (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ _ => ⟨by simp [Ex.ok], by show Int.natAbs 2 < 2 ^ W; exact two_lt hw⟩)
  · have h : PSHT W (.st TRIV) (fun σ => MI0 P I W σ ∧ (Ex.v 21).eval σ ≤ (Ex.c 2).eval σ)
        (fun σ => FinI P I W σ) (fun σ => ind (CBp P I.n σ)) (fun _ => 1 - I.n * eps I.n) 0 (Ttriv I.n) := by
      apply PSHT.st _ (CB_inv16 P I.n) (Inv16.const _)
      rintro σ0 ⟨h0, hle⟩
      simp only [Ex.eval] at hle
      rw [h0.1.lay.2.2.2.1] at hle
      refine (triv_sht P I W σ0 h0).mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨hF, h22⟩
      refine ⟨hF, ?_⟩
      rw [ind_pos (triv_CB P hP I.n (by omega) σ h22)]
      have : (0 : ℝ) ≤ I.n * eps I.n := by positivity
      linarith
    exact h.mono (fun _ h => h) (fun _ h => h) (CB_inv16 P I.n) (CB_inv16 P I.n) (Inv16.const _)
      (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
  · exact loop_psht P hP I W hw
def Tout (n : ℕ) : ℕ := forCost n (Ex.size (.v 21)) (St.cost (.wr (.add (atE 20 (.v 32)) (.c 1))
  (.rd (.add (rgE 4) (.rd (atE 3 (.v 32))))))) + OUTB.cost
theorem goodPot_nonneg (W : ℕ) (Good : List ℤ → Prop) (σ : ℕ → ℤ) : 0 ≤ goodPot W Good σ := by
  unfold goodPot; split_ifs <;> norm_num
theorem out_psht (P : Prm) (I : Graph3) (W : ℕ) :
    PSHT W (.st OUT) (fun σ => FinI P I W σ)
      (fun σ => ∃ out : List ℤ, out.length ≤ I.n ∧ PostS W out σ)
      (goodPot W (Good P I)) (fun σ => ind (CBp P I.n σ)) 0 (Tout I.n) := by
  apply PSHT.st _ (goodPot_inv16 W _) (CB_inv16 P I.n)
  rintro σ0 ⟨g, NB, hM, hV⟩
  refine (out_sht P I W σ0 g NB hM).mono (fun _ h => h) ?_ le_rfl
  intro σ hσ
  refine ⟨⟨outL P I σ0 g, by simp [outL], hσ⟩, ?_⟩
  by_cases hC : CBp P I.n σ0
  · rw [ind_pos hC]
    unfold goodPot
    rw [if_pos ⟨outL P I σ0 g, hσ, outL_good P I W σ0 g NB hM hV hC⟩]
  · rw [ind_neg hC]; exact goodPot_nonneg _ _ _
def Ttot (P : Prm) (n : ℕ) : ℕ := Tsi P n + (Tite P n + Tout n)
def Ktot (P : Prm) (n : ℕ) : ℕ := 0 + (n * (KF P n + 0) + 0)
theorem sp_psht (P : Prm) (hP : Ok P) (I : Graph3) (hI : ThreeColorable I) (W : ℕ)
    (hw : WOK P I.n (STEPof P I.n) W) :
    PSHT W (SP P) (PreS (encGraph I)) (fun σ => ∃ out : List ℤ, out.length ≤ I.n ∧ PostS W out σ)
      (goodPot W (Good P I)) (fun _ => 1 - I.n * eps I.n) (Ktot P I.n) (Ttot P I.n) := by
  have hSI : PSHT W (.st (SI P)) (PreS (encGraph I)) (MI0 P I W) (fun _ => 1 - I.n * eps I.n)
      (fun _ => 1 - I.n * eps I.n) 0 (Tsi P I.n) := by
    apply PSHT.st _ (Inv16.const _) (Inv16.const _)
    intro σ0 hσ0
    exact (si_sht P I W hw hI).mono (fun σ h => h ▸ hσ0) (fun σ h => ⟨h, le_rfl⟩) le_rfl
  exact PSHT.seq hSI (PSHT.seq (ite_psht P hP I W hw) (out_psht P I W))
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
def PB (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n
theorem PB.const (c : ℕ) : PB (fun _ => c) := ⟨Polynomial.C c, fun n => by simp⟩
theorem PB.id : PB (fun n => n) := ⟨Polynomial.X, fun n => by simp⟩
theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩
theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n * g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩
theorem PB.pow {f : ℕ → ℕ} (k : ℕ) (hf : PB f) : PB (fun n => f n ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun n => by rw [Polynomial.eval_pow]; exact Nat.pow_le_pow_left (hp n) k⟩
theorem PB.peval (q : Polynomial ℕ) {f : ℕ → ℕ} (hf : PB f) : PB (fun n => q.eval (f n)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨q.comp p, fun n => by rw [Polynomial.eval_comp]; exact peval_mono q (hp n)⟩
theorem PB_Ttot (P : Prm) : PB (fun n => Ttot P n) := by
  obtain ⟨pT, hT⟩ := TF_poly P
  have hTF : PB (fun n => TF P n) := ⟨pT, hT⟩
  simp only [Ttot, Tsi, Tite, Ttriv, Tloop, Tbody, Tproc, Tcol, Tmg, Tout, forCost, Eof, M1]
  repeat (with_reducible (first | exact PB.const _ | exact PB.id | exact hTF | apply PB.add | apply PB.mul | apply PB.pow | apply PB.peval))
theorem PB_Ktot (P : Prm) : PB (fun n => Ktot P n) := by
  simp only [Ktot, KF]
  repeat (with_reducible (first | exact PB.const _ | exact PB.id | apply PB.add | apply PB.mul | apply PB.pow | apply PB.peval))
def Wneed (P : Prm) (n : ℕ) : ℕ := 64 + (rg P n 21 + n * (2 * n + 3) + 2) +
  (Eof P n + K0 P + M1 P n + 1) + 4 * (tP P + 1) * (n + 1) * (P.p + P.q + 4) + 1
def Wfun (P : Prm) (b : ℕ) : ℕ := Wneed P b + (b + 8) * 2 ^ 55 + b + 1
theorem PB_Wfun (P : Prm) : PB (fun b => Wfun P b) := by
  simp only [Wfun, Wneed, rg, inBase, SZ, Eof, M1]
  repeat (with_reducible (first | exact PB.const _ | exact PB.id | apply PB.add | apply PB.mul | apply PB.pow | apply PB.peval))
theorem Wneed_mono (P : Prm) {n b : ℕ} (h : n ≤ b) : Wneed P n ≤ Wneed P b := by
  simp only [Wneed, rg, inBase, SZ, Eof, M1]
  gcongr
theorem wok_of (P : Prm) (n W : ℕ) (hW : Wneed P n ≤ W) : WOK P n (STEPof P n) W := by
  unfold Wneed at hW
  unfold WOK
  set a := rg P n 21 + n * (2 * n + 3) + 2 with ha
  set e := Eof P n + K0 P + M1 P n + 1 with he
  set A := 4 * (tP P + 1) * (n + 1) with hA
  set k := P.p + P.q + 4 with hk
  have hS1 : STEPof P n < 2 ^ e := by
    unfold STEPof
    have h1 : K0 P + M1 P n < 2 ^ (K0 P + M1 P n) := Nat.lt_two_pow_self
    have h2 : 2 ^ (K0 P + M1 P n) ≤ 2 ^ (Eof P n + K0 P + M1 P n) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ Eof P n ≤ 2 ^ (Eof P n + K0 P + M1 P n) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ e = 2 * 2 ^ (Eof P n + K0 P + M1 P n) := by rw [he, pow_succ]; ring
    omega
  have hSp : 1 ≤ STEPof P n := by
    unfold STEPof; have := Nat.one_le_two_pow (n := Eof P n); omega
  have hNB : NBmax P n (STEPof P n) + 1 ≤ a * STEPof P n := by
    unfold NBmax; rw [ha]; nlinarith
  have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
  have hY : A ^ k ≤ 2 ^ (A * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  calc 2 ^ 64 * (NBmax P n (STEPof P n) + 1) * A ^ k
      ≤ 2 ^ 64 * (2 ^ a * 2 ^ e) * 2 ^ (A * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hNB (Nat.mul_le_mul ha2.le hS1.le))) hY
    _ = 2 ^ (64 + a + e + A * k) := by rw [pow_add, pow_add, pow_add]; ring
    _ < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem runBounded_extra {Pg : Program} {O : Oracle} {c : ℕ → Bool} {x : List ℤ} {B : ℕ}
    {q : Polynomial ℕ} (h : RunBounded Pg O c x B q 0) (e : ℕ) : RunBounded Pg O c x B q e :=
  ⟨h.1, fun t j => le_trans (h.2 t j) (peval_mono q (by omega))⟩
def Bfun (P : Prm) (n : ℕ) : ℕ := 7 * (n * n + 1) + 60 + 3 + Ttot P n + (6 * n + 23) + Ktot P n
theorem PB_Bfun (P : Prm) : PB (fun n => Bfun P n) := by
  obtain ⟨p1, h1⟩ := PB_Ttot P
  obtain ⟨p2, h2⟩ := PB_Ktot P
  have hT : PB (fun n => Ttot P n) := ⟨p1, h1⟩
  have hK : PB (fun n => Ktot P n) := ⟨p2, h2⟩
  simp only [Bfun]
  repeat (with_reducible (first | exact PB.const _ | exact PB.id | exact hT | exact hK | apply PB.add | apply PB.mul))
end MM
open MM in
theorem main_rand (P : Prm) (hP : Ok P) : ∃ C' : ℝ, 0 < C' ∧
    RandSolves encGraph graphSize ThreeColorable graphSize (fun _ => True)
      (fun I out => GoodColoring I out (C' * softPower P.α (P.k + 1) I.n)) := by
  obtain ⟨pB, hpB⟩ := PB_Bfun P
  obtain ⟨qW, hqW⟩ := PB_Wfun P
  refine ⟨Kc P + 1, by linarith [Kc_ge P], (mainP (SP P).code).compile 0, pB, qW, fun I hI => ?_⟩
  have hx : 1 ≤ (encGraph I).length := by rw [encGraph_length]; omega
  have hnb : I.n ≤ bitSize (encGraph I) :=
    le_trans (by rw [encGraph_length]; nlinarith) (length_le_bitSize _)
  have hw : WOK P I.n (STEPof P I.n) (Wfun P (bitSize (encGraph I))) :=
    wok_of P I.n _ (le_trans (Wneed_mono P hnb) (by unfold Wfun; omega))
  have hS := sp_psht P hP I hI _ hw
  have hgrow : growL proPre (2 ^ (bitSize (encGraph I) + 8)) < 2 ^ (Wfun P (bitSize (encGraph I))) := by
    have h := growL_le_pow proPre (2 ^ (bitSize (encGraph I) + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    unfold Wfun; omega
  have hb := hpB I.n
  simp only [Bfun] at hb
  have hB : proCost (encGraph I).length + 3 + Ttot P I.n + emCost I.n ≤ pB.eval I.n := by
    rw [encGraph_length]; unfold proCost emCost; omega
  have hKB : Ktot P I.n ≤ pB.eval I.n := by omega
  have top := top_PT (SP P) (encGraph I) (Wfun P (bitSize (encGraph I))) (Ktot P I.n) (Ttot P I.n)
    I.n (pB.eval I.n) (Good P I) _ qW hx hgrow hS hB hKB (by unfold Wfun; omega) (hqW _)
  refine ⟨fun c => runBounded_extra (top.1 c) _, fun h => absurd trivial h, fun _ => ?_⟩
  have h := le_trans (eps_bound I.n) top.2
  unfold coinFrac at h
  have key : (((1 : ℚ) - 1 / (I.n : ℚ) : ℚ) : ℝ) ≤
      ((((Finset.univ.filter fun c : Fin (pB.eval I.n) → Bool =>
        Good P I (outputAfter ((mainP (SP P).code).compile 0) noOracle (extendCoins c) (encGraph I)
          (pB.eval I.n))).card : ℚ) / 2 ^ (pB.eval I.n) : ℚ) : ℝ) := by
    push_cast; exact h
  exact_mod_cast key
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
def decoinI : Instr → Instr
  | .coin d => .const d 0
  | i => i
def decoin (P : Program) : Program := P.map decoinI
theorem decoin_get (P : Program) (i : ℕ) : (decoin P)[i]? = (P[i]?).map decoinI := by
  simp [decoin]
def SRel (s s' : State) : Prop :=
  s.pc = s'.pc ∧ s.reg = s'.reg ∧ s.cost = s'.cost ∧ s.ansBits = s'.ansBits
theorem isHalted_decoin (P : Program) (s s' : State) (h : s.pc = s'.pc) :
    isHalted (decoin P) s' = isHalted P s := by
  unfold isHalted
  rw [decoin_get, ← h]
  cases P[s.pc]? with
  | none => rfl
  | some i => cases i <;> rfl
theorem step_decoin (P : Program) (c : ℕ → Bool) (s s' : State) (h : SRel s s') :
    SRel (step P noOracle noCoins s) (step (decoin P) noOracle c s') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold step
  rw [decoin_get, ← h1]
  cases hP : P[s.pc]? with
  | none => exact ⟨h1, h2, h3, h4⟩
  | some i =>
    cases i <;> simp only [Option.map_some, decoinI, State.setNext, SRel, noCoins, h1, h2, h3, h4,
      Bool.false_eq_true, if_false] <;> simp
theorem run_decoin (P : Program) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t, SRel (run P noOracle noCoins I t) (run (decoin P) noOracle c I t)
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | t + 1 => step_decoin P c _ _ (run_decoin P c I t)
theorem runBounded_decoin (P : Program) (c : ℕ → Bool) (I : List ℤ) (B : ℕ) (q : Polynomial ℕ)
    (e : ℕ) (h : RunBounded P noOracle noCoins I B q e) :
    RunBounded (decoin P) noOracle c I B q e := by
  obtain ⟨⟨t, ht, hc⟩, hb⟩ := h
  refine ⟨⟨t, ?_, ?_⟩, fun t' j => ?_⟩
  · rw [isHalted_decoin P _ _ (run_decoin P c I t).1]; exact ht
  · rw [← (run_decoin P c I t).2.2.1]; exact hc
  · obtain ⟨_, h2, _, h4⟩ := run_decoin P c I t'
    rw [← h2, ← h4]; exact hb t' j
theorem outputAfter_decoin (P : Program) (c : ℕ → Bool) (I : List ℤ) (B : ℕ) :
    outputAfter (decoin P) noOracle c I B = outputAfter P noOracle noCoins I B := by
  unfold outputAfter outputOf
  rw [← (run_decoin P c I B).2.1]
def dbl (q : Polynomial ℕ) : Polynomial ℕ := q.comp (Polynomial.C 2 * Polynomial.X)
theorem dbl_eval (q : Polynomial ℕ) (a : ℕ) : (dbl q).eval a = q.eval (2 * a) := by
  simp [dbl]
theorem runBounded_shift (P : Program) (c : ℕ → Bool) (x : List ℤ) (B : ℕ) (q q' : Polynomial ℕ)
    (e : ℕ) (he : e ≤ bitSize x) (hq : ∀ a, (dbl q).eval a ≤ q'.eval a)
    (h : RunBounded P noOracle c x B q e) : RunBounded P noOracle c x B q' 0 := by
  obtain ⟨h1, hb⟩ := h
  refine ⟨h1, fun t j => (hb t j).trans ?_⟩
  refine le_trans (peval_mono q (by omega : bitSize x + e + (run P noOracle c x t).ansBits ≤
    2 * (bitSize x + 0 + (run P noOracle c x t).ansBits))) ?_
  rw [← dbl_eval]; exact hq _
theorem n_le_bitSize (I : Graph3) : I.n ≤ bitSize (encGraph I) := by
  refine le_trans ?_ (length_le_bitSize _)
  simp [encGraph]
  nlinarith
theorem combine_rand' (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβq : ∃ p q : ℕ, 0 < q ∧ β = (p : ℝ) / q) :
    (∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      CongruencyTU.RandSolves encGraph graphSize (SparseDomain β n₀)
        graphSize (fun _ => True)
        (fun I out => IsProgressP1 C (softPower α k I.n) I out) ∧
      CongruencyTU.DetSolves encGraph graphSize (DenseDomain β n₀)
        (fun I out => IsProgress C (softPower α k I.n) I out)) →
    ∃ k' : ℕ, ∃ C' : ℝ, 0 < C' ∧
      CongruencyTU.RandSolves encGraph graphSize ThreeColorable graphSize (fun _ => True)
        (fun I out => GoodColoring I out (C' * softPower α k' I.n)) := by
  rintro ⟨k, C, hC, n₀, ⟨Ps, ps, qs, hS⟩, ⟨Pd0, pd, qd, hD⟩⟩
  obtain ⟨p, q, hq, hβe⟩ := hβq
  let P : Prm := Prm.mk α β k C n₀ p q Ps (decoin Pd0) ps pd (dbl qs + dbl qd)
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hβe; linarith
    · exact h0
  have hP : Ok P := by
    refine ⟨hβe, hq, hp, hβ1, hα0, hα1, hC, ?_, ?_⟩
    · intro I hI
      obtain ⟨hb, _, hg⟩ := hS I hI
      refine ⟨fun c => runBounded_shift _ _ _ _ qs _ I.n (n_le_bitSize I)
        (fun a => by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _) (hb c), ?_⟩
      have h2 := hg trivial
      show (1 : ℝ) - 1 / (I.n : ℝ) ≤ ((Finset.univ.filter fun c : Fin (ps.eval I.n) → Bool =>
        IsProgressP1 C (softPower α k I.n) I
          (outputAfter Ps noOracle (extendCoins c) (encGraph I) (ps.eval I.n))).card : ℝ) /
          2 ^ (ps.eval I.n)
      have h3 : (1 : ℚ) - 1 / (I.n : ℚ) ≤ ((Finset.univ.filter fun c : Fin (ps.eval I.n) → Bool =>
          IsProgressP1 C (softPower α k I.n) I
            (outputAfter Ps noOracle (extendCoins c) (encGraph I) (ps.eval I.n))).card : ℚ) /
            2 ^ (ps.eval I.n) := h2
      have h4 := (Rat.cast_le (K := ℝ)).mpr h3
      push_cast at h4
      exact h4
    · intro I hI
      obtain ⟨hb, hg⟩ := hD I hI
      refine ⟨fun c => runBounded_shift _ _ _ _ qd _ I.n (n_le_bitSize I)
        (fun a => by rw [Polynomial.eval_add]; exact Nat.le_add_left _ _) (runBounded_decoin _ _ _ _ _ _ hb), fun c => ?_⟩
      show IsProgress C (softPower α k I.n) I
        (outputAfter (decoin Pd0) noOracle (extendCoins c) (encGraph I) (pd.eval I.n))
      rw [outputAfter_decoin]; exact hg
  obtain ⟨C', hC', h⟩ := main_rand P hP
  exact ⟨k + 1, C', hC', h⟩
end RecGaussColoring.Main.B2R

open RecGaussColoring.Main in
theorem solution (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβq : ∃ p q : ℕ, 0 < q ∧ β = (p : ℝ) / q) :
    (∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      CongruencyTU.RandSolves encGraph graphSize (SparseDomain β n₀)
        graphSize (fun _ => True)
        (fun I out => IsProgressP1 C (softPower α k I.n) I out) ∧
      CongruencyTU.DetSolves encGraph graphSize (DenseDomain β n₀)
        (fun I out => IsProgress C (softPower α k I.n) I out)) →
    ∃ k' : ℕ, ∃ C' : ℝ, 0 < C' ∧
      CongruencyTU.RandSolves encGraph graphSize ThreeColorable graphSize (fun _ => True)
        (fun I out => GoodColoring I out (C' * softPower α k' I.n)) :=
  RecGaussColoring.Main.B2R.combine_rand' α β hα0 hα1 hβ0 hβ1 hβq
