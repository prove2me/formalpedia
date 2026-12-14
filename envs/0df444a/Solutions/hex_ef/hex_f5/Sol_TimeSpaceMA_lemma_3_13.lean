-- Prove2me | solution 1 for TimeSpaceMA.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:58:46.880743+00:00
-- url     : https://prove2.me/submissions/8e873c3d-03aa-4396-9389-872a6cbd0c31

import Definitions.hex_95.hex_c6.Def_TimeSpaceMA_tensorEncode

open TimeSpaceMA

namespace P2M_eff55d7d

variable {q L : ℕ}

/-- Slice decomposition along axis `i`. -/
lemma slice_decomp (G : SubsetSumCode q L) {A : Type*} [AddCommMonoid A] {r : ℕ}
    (z : (Fin (r + 1) → Fin q) → A) (i : Fin (r + 1)) (ℓ : Fin L) (β : Fin r → Fin L) :
    tensorEncode G z (Fin.insertNth (α := fun _ => Fin L) i ℓ β) =
      ∑ j ∈ G.supp ℓ, tensorEncode G
        (fun β' : Fin r → Fin q => z (Fin.insertNth (α := fun _ => Fin q) i j β')) β := by
  unfold tensorEncode sources
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun x => Fin.insertNth (α := fun _ => Fin q) i x.1 x.2)
    (fun p => (p i, Fin.removeNth i p))
  · rintro ⟨j, p'⟩ hx
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
    rw [Fin.forall_iff_succAbove i]
    refine ⟨?_, fun l => ?_⟩
    · simpa using hx.1
    · simpa using hx.2 l
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    refine ⟨by simpa using hp i, fun l => ?_⟩
    have := hp (i.succAbove l)
    simpa [Fin.removeNth] using this
  · rintro ⟨j, p'⟩ _
    simp
  · intro p _
    simp
  · intro x _
    rfl

lemma slice_decomp_cons (G : SubsetSumCode q L) {A : Type*} [AddCommMonoid A] {r : ℕ}
    (z : (Fin (r + 1) → Fin q) → A) (ℓ : Fin L) (β : Fin r → Fin L) :
    tensorEncode G z (Fin.cons ℓ β) =
      ∑ j ∈ G.supp ℓ, tensorEncode G (fun β' : Fin r → Fin q => z (Fin.cons j β')) β := by
  have := slice_decomp G z 0 ℓ β
  simpa only [Fin.insertNth_zero'] using this

lemma sys_codeword (G : SubsetSumCode q L) (σ : Fin q → Fin L) (hσ : G.IsSystematic σ)
    {A : Type*} [AddCommMonoid A] {y : Fin L → A} (hy : G.IsCodeword y) (ℓ : Fin L) :
    y ℓ = ∑ j ∈ G.supp ℓ, y (σ j) := by
  have hσ' : ∀ j, G.supp (σ j) = {j} := hσ
  obtain ⟨w, rfl⟩ := hy
  simp only [SubsetSumCode.encode, hσ', Finset.sum_singleton]

lemma part_a (G : SubsetSumCode q L) {A : Type*} [AddCommMonoid A] {r : ℕ} (hr : 1 ≤ r)
    (z : (Fin r → Fin q) → A) (α : Fin r → Fin L) (i : Fin r) :
    G.IsCodeword (line (tensorEncode G z) α i) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  refine ⟨fun j => tensorEncode G (fun β' => z (Fin.insertNth (α := fun _ => Fin q) i j β'))
    (Fin.removeNth i α), ?_⟩
  funext ℓ
  simp only [line, SubsetSumCode.encode]
  rw [← Fin.insertNth_removeNth i ℓ α, slice_decomp]

lemma part_c (G : SubsetSumCode q L) (σ : Fin q → Fin L) (hσ : G.IsSystematic σ)
    {A : Type*} [AddCommMonoid A] {r : ℕ} (z : (Fin (r + 1) → Fin q) → A) (i : Fin (r + 1))
    (j : Fin q) (β : Fin r → Fin L) :
    tensorEncode G z (Fin.insertNth (α := fun _ => Fin L) i (σ j) β) =
      tensorEncode G (fun β' : Fin r → Fin q => z (Fin.insertNth (α := fun _ => Fin q) i j β')) β := by
  have hσ' : ∀ j, G.supp (σ j) = {j} := hσ
  rw [slice_decomp, hσ', Finset.sum_singleton]

lemma tensorEncode_zero_dim (G : SubsetSumCode q L) {A : Type*} [AddCommMonoid A]
    (z : (Fin 0 → Fin q) → A) (α : Fin 0 → Fin L) :
    tensorEncode G z α = z default := by
  have h1 : sources G α = Finset.univ := by
    ext p; simp [sources, Fintype.mem_piFinset]
  rw [tensorEncode, h1, Finset.univ_unique, Finset.sum_singleton]

lemma part_b (G : SubsetSumCode q L) (σ : Fin q → Fin L) (hσ : G.IsSystematic σ)
    {A : Type*} [AddCommMonoid A] : ∀ (r : ℕ) (Y : (Fin r → Fin L) → A),
    (∀ (α : Fin r → Fin L) (i : Fin r), G.IsCodeword (line Y α i)) →
    Y = tensorEncode G (fun p => Y (σ ∘ p)) := by
  intro r
  induction r with
  | zero =>
    intro Y _
    funext α
    rw [tensorEncode_zero_dim]
    congr 1
    exact Subsingleton.elim _ _
  | succ r ih =>
    intro Y hY
    have hslice : ∀ ℓ, (fun β => Y (Fin.cons ℓ β)) =
        tensorEncode G (fun p' => Y (Fin.cons ℓ (σ ∘ p'))) := by
      intro ℓ
      apply ih (fun β => Y (Fin.cons ℓ β))
      intro β k
      have : line (fun β => Y (Fin.cons ℓ β)) β k = line Y (Fin.cons ℓ β) k.succ := by
        funext m; simp only [line, Fin.cons_update]
      rw [this]; exact hY _ _
    have hline0 : ∀ (ℓ : Fin L) (β : Fin r → Fin L),
        Y (Fin.cons ℓ β) = ∑ j ∈ G.supp ℓ, Y (Fin.cons (σ j) β) := by
      intro ℓ β
      have hc := sys_codeword G σ hσ (hY (Fin.cons ℓ β) 0) ℓ
      simpa only [line, Fin.update_cons_zero] using hc
    funext α
    rw [← Fin.cons_self_tail α, slice_decomp_cons, hline0]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h2 := congrFun (hslice (σ j)) (Fin.tail α)
    rw [h2]
    congr 1
    funext p'
    rw [Fin.comp_cons]

lemma count_cons {r : ℕ} (P : (Fin (r + 1) → Fin L) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ ℓ, (Finset.univ.filter (fun β : Fin r → Fin L => P (Fin.cons ℓ β))).card := by
  rw [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin L)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [Finset.card_filter]
  rfl

open Classical in
lemma dist_nat (G : SubsetSumCode q L) (hG : G.HasGroupDistance) :
    ∀ (r : ℕ) (A : Type) [AddCommGroup A] (z : (Fin r → Fin q) → A), z ≠ 0 →
      q ^ r ≤ (Finset.univ.filter fun α => tensorEncode G z α ≠ 0).card := by
  intro r
  induction r with
  | zero =>
    intro A _ z hz
    simp only [pow_zero]
    apply Finset.card_pos.mpr
    refine ⟨default, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tensorEncode_zero_dim]
    intro h0
    apply hz
    funext p
    rw [Subsingleton.elim p default, h0]
    rfl
  | succ r ih =>
    intro A _ z hz
    let zj : Fin q → (Fin r → Fin q) → A := fun j p' => z (Fin.cons j p')
    let W : Fin q → ((Fin r → Fin L) → A) := fun j => tensorEncode G (zj j)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hz
    have hq : 0 < q := Fin.pos (p 0)
    have hW : W ≠ 0 := by
      intro hW0
      have hzj : zj (p 0) ≠ 0 := by
        intro h0
        apply hp
        have := congrFun h0 (Fin.tail p)
        simpa [zj, Fin.cons_self_tail] using this
      have h1 := ih A (zj (p 0)) hzj
      have hpos : 0 < (Finset.univ.filter fun β => tensorEncode G (zj (p 0)) β ≠ 0).card :=
        lt_of_lt_of_le (pow_pos hq r) h1
      obtain ⟨β, hβ⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      apply hβ
      have := congrFun (congrFun hW0 (p 0)) β
      simpa [W] using this
    have hdist0 := hG ((Fin r → Fin L) → A) W hW
    set good := Finset.univ.filter fun ℓ => G.encode W ℓ ≠ 0 with hgood
    have hdist : q ≤ good.card := by
      convert hdist0 using 2
      ext ℓ
      simp [hgood]
    have hslice : ∀ ℓ β, tensorEncode G z (Fin.cons ℓ β) =
        tensorEncode G (fun p' => ∑ j ∈ G.supp ℓ, zj j p') β := by
      intro ℓ β
      rw [slice_decomp_cons]
      unfold tensorEncode
      rw [Finset.sum_comm]
    have hgoodcount : ∀ ℓ ∈ good, q ^ r ≤
        (Finset.univ.filter fun β : Fin r → Fin L => tensorEncode G z (Fin.cons ℓ β) ≠ 0).card := by
      intro ℓ hℓ
      simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      have hne : (fun p' => ∑ j ∈ G.supp ℓ, zj j p') ≠ 0 := by
        intro h0
        apply hℓ
        funext β
        have : G.encode W ℓ β = tensorEncode G (fun p' => ∑ j ∈ G.supp ℓ, zj j p') β := by
          simp only [SubsetSumCode.encode, W, Finset.sum_apply]
          unfold tensorEncode
          rw [Finset.sum_comm]
        rw [this, h0]
        simp [tensorEncode]
      have h1 := ih A _ hne
      simp only [hslice]
      exact h1
    rw [count_cons]
    calc q ^ (r + 1) = q * q ^ r := by ring
      _ ≤ good.card * q ^ r := Nat.mul_le_mul_right _ hdist
      _ = good.card • q ^ r := by rw [smul_eq_mul]
      _ ≤ ∑ ℓ ∈ good, (Finset.univ.filter fun β : Fin r → Fin L =>
            tensorEncode G z (Fin.cons ℓ β) ≠ 0).card :=
          Finset.card_nsmul_le_sum _ _ _ hgoodcount
      _ ≤ ∑ ℓ, (Finset.univ.filter fun β : Fin r → Fin L =>
            tensorEncode G z (Fin.cons ℓ β) ≠ 0).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- `ℚ/ℤ`. -/
abbrev QZ : Type := ℚ ⧸ (Int.castAddHom ℚ).range

noncomputable def πQ : ℚ →+ QZ := QuotientAddGroup.mk' _

lemma πQ_eq_zero (x : ℚ) : πQ x = 0 ↔ ∃ n : ℤ, x = n := by
  simp only [πQ, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_range, Int.coe_castAddHom]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩

lemma integral_gen (G : SubsetSumCode q L) (hG : G.HasGroupDistance) {B : Type} [AddCommGroup B]
    {C : Type} [AddCommGroup C] (π : B →+ C) (r : ℕ) (hr : 1 ≤ r)
    (W' : (Fin r → Fin L) → B) (hW : ∀ α, π (W' α) = 0)
    (z : (Fin r → Fin q) → B) (h : relHamming W' (tensorEncode G z) < G.delta ^ r) :
    ∀ p, π (z p) = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨p, hp⟩ := hne
  have hz : (fun p => π (z p)) ≠ 0 := by
    intro h0; exact hp (congrFun h0 p)
  have hcount := dist_nat G hG r C (fun p => π (z p)) hz
  have hte : ∀ α, tensorEncode G (fun p => π (z p)) α = π (tensorEncode G z α) := by
    intro α; simp [tensorEncode, map_sum]
  have hsub : (Finset.univ.filter fun α => tensorEncode G (fun p => π (z p)) α ≠ 0) ⊆
      (Finset.univ.filter fun α => W' α ≠ tensorEncode G z α) := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    intro heq
    rw [hte, ← heq, hW] at hα
    exact hα rfl
  have hle := hcount.trans (Finset.card_le_card hsub)
  have hrel : relHamming W' (tensorEncode G z) =
      ((Finset.univ.filter fun α => W' α ≠ tensorEncode G z α).card : ℝ) / (L : ℝ) ^ r := by
    unfold relHamming
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    congr 2
  rw [hrel] at h
  unfold SubsetSumCode.delta at h
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    have hr0 : r ≠ 0 := by omega
    simp [zero_pow hr0] at h
  · have hLr : (0 : ℝ) < (L : ℝ) ^ r := by positivity
    rw [div_pow, div_lt_div_iff_of_pos_right hLr] at h
    have : ((q ^ r : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun α => W' α ≠ tensorEncode G z α).card : ℝ) := by
      exact_mod_cast hle
    push_cast at this
    linarith

end P2M_eff55d7d

open P2M_eff55d7d in
open Classical in
theorem solution {q L : ℕ} (G : SubsetSumCode q L) (σ : Fin q → Fin L) (hσ : G.IsSystematic σ)
    (hG : G.HasGroupDistance) :
    (∀ (A : Type) [AddCommGroup A] (r : ℕ), 1 ≤ r → ∀ (z : (Fin r → Fin q) → A)
        (α : Fin r → Fin L) (i : Fin r), G.IsCodeword (line (tensorEncode G z) α i)) ∧
    (∀ (A : Type) [AddCommGroup A] (r : ℕ), 1 ≤ r → ∀ Y : (Fin r → Fin L) → A,
        (∀ (α : Fin r → Fin L) (i : Fin r), G.IsCodeword (line Y α i)) → IsTensorCodeword G Y) ∧
    (∀ (A : Type) [AddCommGroup A] (r : ℕ) (z : (Fin (r + 1) → Fin q) → A) (i : Fin (r + 1))
        (j : Fin q) (β : Fin r → Fin L),
        tensorEncode G z (Fin.insertNth (α := fun _ => Fin L) i (σ j) β) =
          tensorEncode G (fun β' : Fin r → Fin q => z (Fin.insertNth (α := fun _ => Fin q) i j β')) β) ∧
    (∀ (A : Type) [AddCommGroup A] (r : ℕ), 1 ≤ r → ∀ z : (Fin r → Fin q) → A, z ≠ 0 →
        G.delta ^ r * (L : ℝ) ^ r ≤
          ((Finset.univ.filter fun α => tensorEncode G z α ≠ 0).card : ℝ)) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (W : (Fin r → Fin L) → ℤ) (z : (Fin r → Fin q) → ℚ),
        relHamming (fun α => (W α : ℚ)) (tensorEncode G z) < G.delta ^ r →
        ∀ p, ∃ n : ℤ, z p = n) ∧
    (∀ (r d : ℕ), 1 ≤ r → ∀ (W : (Fin r → Fin L) → Fin d → ℤ) (z : (Fin r → Fin q) → Fin d → ℚ),
        relHamming (fun α k => (W α k : ℚ)) (tensorEncode G z) < G.delta ^ r →
        ∀ p k, ∃ n : ℤ, z p k = n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ r hr z α i
    exact part_a G hr z α i
  · intro A _ r _ Y hY
    exact ⟨_, part_b G σ hσ r Y hY⟩
  · intro A _ r z i j β
    exact part_c G σ hσ z i j β
  · intro A _ r hr z hz
    have h1 := dist_nat G hG r A z hz
    unfold SubsetSumCode.delta
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      have hr0 : r ≠ 0 := by omega
      simp [zero_pow hr0]
    · have hL' : ((L : ℝ) ^ r) ≠ 0 := by positivity
      rw [div_pow, div_mul_cancel₀ _ hL']
      exact_mod_cast h1
  · intro r hr W z h p
    have := integral_gen G hG πQ r hr (fun α => (W α : ℚ))
      (fun α => (πQ_eq_zero _).mpr ⟨W α, rfl⟩) z h p
    exact (πQ_eq_zero _).mp this
  · intro r d hr W z h p k
    have := integral_gen G hG (AddMonoidHom.compLeft πQ (Fin d)) r hr
      (fun α k => (W α k : ℚ))
      (fun α => by
        funext k
        simp only [AddMonoidHom.compLeft_apply, Function.comp_apply, Pi.zero_apply]
        exact (πQ_eq_zero _).mpr ⟨W α k, rfl⟩) z h p
    have hk := congrFun this k
    simp only [AddMonoidHom.compLeft_apply, Function.comp_apply, Pi.zero_apply] at hk
    exact (πQ_eq_zero _).mp hk
