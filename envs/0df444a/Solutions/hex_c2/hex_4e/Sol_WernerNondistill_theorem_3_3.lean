-- Prove2me | solution 1 for WernerNondistill.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:30:50.576677+00:00
-- url     : https://prove2.me/submissions/e96d280e-9117-4c9e-89a1-62b14a84f02b

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal
import Theorems.hex_93.hex_75.Thm_WernerNondistill_lemma_3_2
import Theorems.hex_8c.hex_8b.Thm_WernerNondistill_lemma_8_1

open Matrix
open scoped ComplexOrder

namespace T33aux

open WernerNondistill

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  have h : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [h, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

/-- The qubit marginal of `contrPsi e` for an orthonormal pair. -/
lemma marg_contrPsi (e : Fin 2 → (∀ i, ι i) → ℂ) (he : IsOrthonormalPair e) (s t : Fin 2) :
    ∑ x, contrPsi e (x, s) * star (contrPsi e (x, t)) = if s = t then (1 / 2 : ℂ) else 0 := by
  have h := he t s
  simp only [contrPsi, star_mul']
  have e1 : ∑ x, ((Real.sqrt 2 : ℂ))⁻¹ * e s x * (star ((Real.sqrt 2 : ℂ))⁻¹ * star (e t x)) =
      (((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹) * (star (e t) ⬝ᵥ e s) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.star_apply]; ring
  rw [e1, h, sqrt2_inv_sq]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst, Ne.symm hst]

lemma merge_empty (a : ∀ i : {i // i ∈ (∅ : Finset (Fin k))}, ι i)
    (z : ∀ i : {i // i ∉ (∅ : Finset (Fin k))}, ι i) :
    merge ∅ a z = fun i => z ⟨i, Finset.notMem_empty i⟩ := by
  funext i
  simp only [merge]
  rw [dif_neg (Finset.notMem_empty _)]

/-- `ρ_∅Q ⊗ I = ½ I` acting on `δ`, for `ψ = contrPsi e`. -/
lemma margEmbed_empty (e : Fin 2 → (∀ i, ι i) → ℂ) (he : IsOrthonormalPair e)
    (δ : (∀ i, ι i) × Fin 2 → ℂ) :
    margEmbed (∅ : Finset (Fin k)) (contrPsi e) *ᵥ δ = (1 / 2 : ℂ) • δ := by
  have hsum : ∀ (s t : Fin 2),
      ∑ z : (∀ i : {i // i ∉ (∅ : Finset (Fin k))}, ι i),
        contrPsi e ((fun i => z ⟨i, Finset.notMem_empty i⟩), s) *
          star (contrPsi e ((fun i => z ⟨i, Finset.notMem_empty i⟩), t)) =
        ∑ x, contrPsi e (x, s) * star (contrPsi e (x, t)) := by
    intro s t
    let E : (∀ i : {i // i ∉ (∅ : Finset (Fin k))}, ι i) ≃ (∀ i, ι i) :=
      { toFun := fun z i => z ⟨i, Finset.notMem_empty i⟩
        invFun := fun x i => x i
        left_inv := fun z => rfl
        right_inv := fun x => rfl }
    exact Fintype.sum_equiv E _ _ (fun z => rfl)
  have hcond : ∀ p q : (∀ i, ι i) × Fin 2,
      ((fun i : {i // i ∉ (∅ : Finset (Fin k))} => p.1 i) =
        (fun i : {i // i ∉ (∅ : Finset (Fin k))} => q.1 i)) ↔ p.1 = q.1 := by
    intro p q
    constructor
    · intro h; funext i; exact congrFun h ⟨i, Finset.notMem_empty _⟩
    · intro h; rw [h]
  have hentry : ∀ p q : (∀ i, ι i) × Fin 2, margEmbed (∅ : Finset (Fin k)) (contrPsi e) p q =
      if p.1 = q.1 then (if p.2 = q.2 then (1 / 2 : ℂ) else 0) else 0 := by
    intro p q
    simp only [margEmbed, Matrix.of_apply, merge_empty]
    by_cases h : p.1 = q.1
    · rw [if_pos ((hcond p q).mpr h), if_pos h, hsum, marg_contrPsi e he]
    · rw [if_neg (mt (hcond p q).mp h), if_neg h]
  funext p
  simp only [Matrix.mulVec, dotProduct, hentry, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Fin.sum_univ_two]
    obtain ⟨x, s⟩ := p
    fin_cases s <;> simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg (fun h => hb h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equation (28): `⟨δ, H_k(ψ) δ⟩ = q_k(−1/2, C)`. -/
lemma identity (hk : 1 ≤ k) (e d : Fin 2 → (∀ i, ι i) → ℂ) (he : IsOrthonormalPair e) :
    star (contrDelta d) ⬝ᵥ (Hk (contrPsi e) *ᵥ contrDelta d) =
      ((qForm (-1 / 2) (contrC e d) : ℝ) : ℂ) := by
  have h32 := fun J => WernerNondistill.lemma_3_2 k hk e d he J
  have h0 : star (contrDelta d) ⬝ᵥ contrDelta d =
      ((frobSq (ptraceJ (∅ : Finset (Fin k)) (contrC e d)) : ℝ) : ℂ) := by
    have h := h32 ∅
    rw [margEmbed_empty e he, dotProduct_smul, smul_eq_mul] at h
    have h2 : star (contrDelta d) ⬝ᵥ contrDelta d =
        2 * ((1 / 2 * frobSq (ptraceJ (∅ : Finset (Fin k)) (contrC e d)) : ℝ) : ℂ) := by
      rw [← h]; ring
    rw [h2]; push_cast; ring
  unfold Hk
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, h32, h0]
  unfold qForm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset (Fin k) => J.Nonempty)]
  have hne : (Finset.univ.filter (fun J : Finset (Fin k) => ¬ J.Nonempty)) = {∅} := by
    ext J
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hne, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul]
  push_cast
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

lemma margEmbed_herm (J : Finset (Fin k)) (ψ : (∀ i, ι i) × Fin 2 → ℂ) :
    (margEmbed J ψ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  simp only [margEmbed, Matrix.of_apply]
  by_cases h : (fun i : {i // i ∉ J} => p.1 i) = (fun i : {i // i ∉ J} => q.1 i)
  · rw [if_pos h, if_pos h.symm, star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star, mul_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero]

lemma Hk_herm (ψ : (∀ i, ι i) × Fin 2 → ℂ) : (Hk ψ).IsHermitian := by
  unfold Hk
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Matrix.conjTranspose_smul, (margEmbed_herm J ψ).eq, Complex.star_def, Complex.conj_ofReal]

lemma rank_contrC (e d : Fin 2 → (∀ i, ι i) → ℂ) : (contrC e d).rank ≤ 2 := by
  have h : contrC e d = (Matrix.of fun x (r : Fin 2) => e r x) *
      (Matrix.of fun (r : Fin 2) y => star (d r y)) := by
    ext x y
    simp [contrC, Matrix.mul_apply]
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans (by simp)

lemma admissible_repr (ψ : (∀ i, ι i) × Fin 2 → ℂ) (hψ : IsAdmissible ψ) :
    ∃ e : Fin 2 → (∀ i, ι i) → ℂ, IsOrthonormalPair e ∧ contrPsi e = ψ := by
  refine ⟨fun s x => (Real.sqrt 2 : ℂ) * ψ (x, s), ?_, ?_⟩
  · intro r s
    have hm := congrFun (congrFun hψ.2 s) r
    simp only [qubitMarginal, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hm
    have h2 : star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    have e1 : star (fun x => (Real.sqrt 2 : ℂ) * ψ (x, r)) ⬝ᵥ (fun x => (Real.sqrt 2 : ℂ) * ψ (x, s)) =
        (star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * ∑ x, ψ (x, s) * star (ψ (x, r)) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.star_apply, star_mul']; ring
    rw [e1, hm, h2]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  · funext p
    simp only [contrPsi]
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

lemma contrPsi_admissible (e : Fin 2 → (∀ i, ι i) → ℂ) (he : IsOrthonormalPair e) :
    IsAdmissible (contrPsi e) := by
  refine ⟨?_, ?_⟩
  · unfold vecNormSq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : ∀ s : Fin 2, ∑ x, ‖contrPsi e (x, s)‖ ^ 2 = 1 / 2 := by
      intro s
      have hm := marg_contrPsi e he s s
      rw [if_pos rfl] at hm
      have e1 : ∀ x, contrPsi e (x, s) * star (contrPsi e (x, s)) =
          ((‖contrPsi e (x, s)‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [e1] at hm
      have : ((∑ x, ‖contrPsi e (x, s)‖ ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, hm]; push_cast; ring
      exact_mod_cast this
    simp only [h, Fin.sum_univ_two]; norm_num
  · ext s t
    simp only [qubitMarginal, Matrix.of_apply, marg_contrPsi e he, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp

lemma decomp {X : Type} [Fintype X] [DecidableEq X] (C : Matrix X X ℂ) (hC : C.rank = 2) :
    ∃ e d : Fin 2 → X → ℂ, IsOrthonormalPair e ∧ C = contrC e d := by
  have hA : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
  set b := hA.eigenvectorBasis with hb
  set μ := hA.eigenvalues with hμ
  set u : X → X → ℂ := fun i => ⇑(b i) with hu
  have hrank : Fintype.card {i // μ i ≠ 0} = 2 := by
    rw [hμ, ← hA.rank_eq_card_non_zero_eigs, Matrix.rank_self_mul_conjTranspose, hC]
  obtain ⟨t1, t2, hne, hset⟩ : ∃ t1 t2, t1 ≠ t2 ∧
      Finset.univ.filter (fun i => μ i ≠ 0) = {t1, t2} := by
    apply Finset.card_eq_two.mp
    rw [← Fintype.card_subtype]; exact hrank
  have horth : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [dotProduct_comm]; exact h
  have hcomp : ∀ x z, ∑ i, u i x * star (u i z) = if x = z then 1 else 0 := by
    intro x z
    have hU : (hA.eigenvectorUnitary : Matrix X X ℂ) * star (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    have h := congrFun (congrFun hU x) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hker : ∀ i, μ i = 0 → ∀ y, ∑ z, C z y * star (u i z) = 0 := by
    intro i hi y
    have hv : Cᴴ *ᵥ u i = 0 := by
      have hn : (star (Cᴴ *ᵥ u i) ⬝ᵥ (Cᴴ *ᵥ u i)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, hu]
        simp only
        rw [Matrix.IsHermitian.mulVec_eigenvectorBasis, ← hμ, hi, zero_smul, dotProduct_zero]
      exact dotProduct_star_self_eq_zero.mp (by rw [← hn]) |> fun h => by
        simpa using (dotProduct_self_star_eq_zero.mp (by rwa [dotProduct_comm] at hn))
    have := congrFun hv y
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at this
    have h2 := congrArg star this
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star]
  refine ⟨![u t1, u t2], ![Cᴴ *ᵥ u t1, Cᴴ *ᵥ u t2], ?_, ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s <;> simp [horth, hne, Ne.symm hne]
  · ext x y
    have hstar : ∀ v : X → ℂ, star ((Cᴴ *ᵥ v) y) = ∑ z, C z y * star (v z) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star]
    simp only [contrC, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, hstar]
    have h1 : C x y = ∑ i, u i x * ∑ z, C z y * star (u i z) := by
      have : C x y = ∑ z, (∑ i, u i x * star (u i z)) * C z y := by
        simp only [hcomp]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [if_neg (Ne.symm hz), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos rfl, one_mul]
      rw [this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => μ i ≠ 0), hset,
      Finset.sum_pair hne]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ μ i ≠ 0), u i x * ∑ z, C z y * star (u i z) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : μ i = 0 := by simpa using (Finset.mem_filter.mp hi).2
      rw [hker i hi' y, mul_zero]
    rw [h0, add_zero]

end T33aux

open WernerNondistill T33aux in
/-- **Theorem 3.3** (qubit-marginal formulation). For fixed `k ≥ 1` and `U1, …, Uk`:
`q_k(−1/2, C) ≥ 0` for every `C` of rank at most two iff `H_k(ψ) ⪰ 0` for every unit `ψ` with
`ρ_Q = I/2`; and for `C, ψ, δ` as in (25), `⟨δ, H_k(ψ) δ⟩ = q_k(−1/2, C)`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] :
    ((∀ C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ, C.rank ≤ 2 → 0 ≤ qForm (-1 / 2) C) ↔
      ∀ ψ : (∀ i, ι i) × Fin 2 → ℂ, IsAdmissible ψ → (Hk ψ).PosSemidef) ∧
    ∀ e d : Fin 2 → (∀ i, ι i) → ℂ, IsOrthonormalPair e →
      star (contrDelta d) ⬝ᵥ (Hk (contrPsi e) *ᵥ contrDelta d) =
        ((qForm (-1 / 2) (contrC e d) : ℝ) : ℂ) := by
  refine ⟨⟨fun h ψ hψ => ?_, fun h C hC => ?_⟩, fun e d he => identity hk e d he⟩
  · obtain ⟨e, he, rfl⟩ := admissible_repr ψ hψ
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Hk_herm _, fun δ => ?_⟩
    have hδ : δ = contrDelta (fun s x => δ (x, s)) := rfl
    rw [hδ, identity hk e _ he]
    exact_mod_cast h _ (rank_contrC e _)
  · rcases Nat.lt_or_ge C.rank 2 with h1 | h2
    · exact WernerNondistill.lemma_8_1 k hk (-1 / 2) (by norm_num) (by norm_num) C (by omega)
    · obtain ⟨e, d, he, rfl⟩ := decomp C (le_antisymm hC h2)
      have hpsd := h (contrPsi e) (contrPsi_admissible e he)
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (contrDelta d)
      rw [identity hk e d he] at this
      exact_mod_cast this
