-- Prove2me | solution 1 for SparseRatInterp.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:54:01.693394+00:00
-- url     : https://prove2.me/submissions/ab71fa98-e2b2-40d1-b2d8-1cf097e91c4b

/- Claim 3.2 is replayed from the accepted Prove2Me proof by martelus trismortuus, submission e1c3ed99-3d59-4185-acb9-c694407bc3d7, under Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0). Its theorem binding was renamed to compose this proof. -/
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

section -- Claim32Replay

set_option maxHeartbeats 1000000

open MvPolynomial SparseLowFactors.BoundedDeg
namespace SparseRatInterp

theorem _root_.SparseRatInterp.replayed_claim32 {K : Type} [Field K] (N δ : ℕ) (f : Fin N → Polynomial K)
    (hgcd : ∀ c : Polynomial K, (∀ j, c ∣ f j) → IsUnit c)
    (hδ : δ = Finset.univ.sup fun j => (f j).natDegree) (hδ1 : 1 ≤ δ) :
    (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) =>
        (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r).rank = 2 * δ  := by
  classical
  set M := (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) => (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r) with hM
  -- a member of maximal degree
  have Npos : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    rw [Finset.univ_eq_empty, Finset.sup_empty] at hδ
    simp at hδ; omega
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N)) ⟨⟨0, Npos⟩, Finset.mem_univ _⟩ (fun j => (f j).natDegree)
  have degg : (f j0).natDegree = δ := by rw [hδ]; exact hj0.symm
  set g := f j0 with hg
  have g0 : g ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at degg; omega
  have degle : ∀ j, (f j).natDegree ≤ δ := fun j => by
    rw [hδ]; exact Finset.le_sup (f := fun j => (f j).natDegree) (Finset.mem_univ j)
  -- Bezout
  have bez : ∃ a : Fin N → Polynomial K, ∑ j, a j * f j = 1 := by
    set I : Ideal (Polynomial K) := Ideal.span (Set.range f) with hI
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    have du : IsUnit d := by
      refine hgcd d (fun j => ?_)
      have : f j ∈ I := Ideal.subset_span ⟨j, rfl⟩
      rw [hd] at this
      exact Ideal.mem_span_singleton.1 this
    have one : (1 : Polynomial K) ∈ I := by
      have : I = ⊤ := by
        rw [hd]; exact Ideal.span_singleton_eq_top.2 du
      rw [this]; exact Submodule.mem_top
    exact Ideal.mem_span_range_iff_exists_fun.1 one
  obtain ⟨a, ha⟩ := bez
  have surj : ∀ h : Polynomial K, h.degree < ((2*δ : ℕ) : WithBot ℕ) →
      ∃ b : Fin N → Polynomial K, (∀ j, (b j).degree < (δ : WithBot ℕ)) ∧ ∑ j, b j * f j = h := by
    intro h hh
    set r : Fin N → Polynomial K := fun j => (h * a j) % g with hr
    set q : Fin N → Polynomial K := fun j => (h * a j) / g with hq
    have gdeg : g.degree = (δ : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree g0, degg]
    have rdeg : ∀ j, (r j).degree < (δ : WithBot ℕ) := fun j => by
      rw [← gdeg]; exact Polynomial.degree_mod_lt _ g0
    set r' : Fin N → Polynomial K := Function.update r j0 0 with hr'
    set T := ∑ j, r' j * f j with hT
    set Q := (∑ j, q j * f j) + r j0 with hQ
    have id : h = Q * g + T := by
      have e1 : h = ∑ j, (h * a j) * f j := by
        conv_lhs => rw [← mul_one h, ← ha, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have e2 : ∀ j, (h * a j) * f j = (q j * f j) * g + r j * f j := by
        intro j
        have := EuclideanDomain.div_add_mod (h * a j) g
        conv_lhs => rw [← this]
        simp only [hq, hr]; ring
      have e3 : ∑ j, r j * f j = T + r j0 * g := by
        rw [hT, ← Finset.sum_erase_add _ _ (Finset.mem_univ j0), ← Finset.sum_erase_add _ (fun j => r' j * f j) (Finset.mem_univ j0)]
        have : ∑ x ∈ Finset.univ.erase j0, r x * f x = ∑ x ∈ Finset.univ.erase j0, r' x * f x :=
          Finset.sum_congr rfl (fun x hx => by rw [hr', Function.update_of_ne (Finset.ne_of_mem_erase hx)])
        rw [this, hr', Function.update_self, zero_mul, add_zero]
      conv_lhs => rw [e1, Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_add_distrib, ← Finset.sum_mul, e3]
      rw [hQ]; ring
    have r'deg : ∀ j, (r' j).degree < (δ : WithBot ℕ) := by
      intro j
      by_cases hj : j = j0
      · rw [hr', hj, Function.update_self, Polynomial.degree_zero]; exact WithBot.bot_lt_coe δ
      · rw [hr', Function.update_of_ne hj]; exact rdeg j
    have Tdeg : T.degree < ((2*δ : ℕ) : WithBot ℕ) := by
      rw [hT]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun j _ => ?_))
      rcases eq_or_ne (r' j) 0 with h0 | h0
      · rw [h0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have h1 : (r' j).natDegree < δ := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (r'deg j)
      have h2 : (r' j * f j).natDegree < 2*δ := by
        have := (Polynomial.natDegree_mul_le (p := r' j) (q := f j))
        have := degle j
        omega
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.2 h2)
    have Qdeg : Q.degree < (δ : WithBot ℕ) := by
      rcases eq_or_ne Q 0 with h0 | h0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have prod : (Q * g).degree < ((2*δ : ℕ) : WithBot ℕ) := by
        have : Q * g = h - T := by rw [id]; ring
        rw [this]
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hh Tdeg)
      have nd : (Q * g).natDegree < 2*δ := (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero h0 g0)).2 prod
      rw [Polynomial.natDegree_mul h0 g0, degg] at nd
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).1 (by omega)
    refine ⟨Function.update r' j0 Q, fun j => ?_, ?_⟩
    · by_cases hj : j = j0
      · rw [hj, Function.update_self]; exact Qdeg
      · rw [Function.update_of_ne hj]; exact r'deg j
    · have : ∑ j, Function.update r' j0 Q j * f j = T + Q * g := by
        rw [hT, ← Finset.sum_erase_add _ _ (Finset.mem_univ j0), ← Finset.sum_erase_add _ (fun j => r' j * f j) (Finset.mem_univ j0)]
        have : ∑ x ∈ Finset.univ.erase j0, Function.update r' j0 Q x * f x = ∑ x ∈ Finset.univ.erase j0, r' x * f x :=
          Finset.sum_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
        rw [this, Function.update_self, hr', Function.update_self, zero_mul, add_zero]
      rw [this, id, add_comm]
  have range : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    set h : Polynomial K := ∑ i : Fin (2*δ), Polynomial.monomial (i:ℕ) (v i) with hh
    have hdeg : h.degree < ((2*δ : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun i _ => ?_))
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.2 i.2)
    obtain ⟨b, bd, bs⟩ := surj h hdeg
    refine ⟨fun c => (b c.1).coeff c.2, ?_⟩
    funext i
    have expand : ∀ j, b j = ∑ k : Fin δ, Polynomial.C ((b j).coeff k) * Polynomial.X ^ (k:ℕ) := by
      intro j
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((b j).coeff k) * Polynomial.X ^ k)]
      rcases eq_or_ne (b j) 0 with h0 | h0
      · rw [h0]; simp
      exact (b j).as_sum_range_C_mul_X_pow' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 (bd j))
    have vi : h.coeff i = v i := by
      rw [hh, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
      · intro k _ hk
        rw [Polynomial.coeff_monomial, if_neg (fun e => hk (Fin.ext e))]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← vi, ← bs, Polynomial.finsetSum_coeff]
    show ∑ c : Fin N × Fin δ, M i c * (b c.1).coeff c.2 = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    conv_rhs => rw [expand j, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm]
    rfl
  unfold Matrix.rank
  rw [range, finrank_top, Module.finrank_fin_fun]


end SparseRatInterp

end

section -- SparseUniSpecialization


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

noncomputable def splitAt {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial {k : Fin n // k ≠ i} F) :=
  (optionEquivLeft F _).toAlgHom.comp (rename (Equiv.optionSubtypeNe i).symm)

theorem splitAt_injective {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    Function.Injective (splitAt (F := F) i) :=
  (optionEquivLeft F _).injective.comp
    (rename_injective _ (Equiv.optionSubtypeNe i).symm.injective)

theorem uniIn_eq_map_splitAt {F : Type} [Field F] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    uniIn i p = (splitAt i p).map (rename (R := F) (Subtype.val : {k : Fin n // k ≠ i} → Fin n)).toRingHom := by
  change aeval (fun k : Fin n => if k = i then Polynomial.X else Polynomial.C (X k)) p =
    ((Polynomial.mapAlgHom (rename (R := F) (Subtype.val : {k : Fin n // k ≠ i} → Fin n))).comp
      (splitAt i)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = i
  · subst k
    simp [splitAt]
  · simp [splitAt, hk, Equiv.optionSubtypeNe_symm_of_ne hk]

theorem uniIn_injective {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    Function.Injective (uniIn (F := F) i) := by
  intro p q h
  rw [uniIn_eq_map_splitAt, uniIn_eq_map_splitAt] at h
  exact splitAt_injective i (Polynomial.map_injective _ (rename_injective _ Subtype.val_injective) h)

theorem uniIn_natDegree {F : Type} [Field F] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    (uniIn i p).natDegree = p.degreeOf i := by
  rw [uniIn_eq_map_splitAt, Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective)]
  exact (degreeOf_eq_natDegree i p).symm

/-- All coefficients of the univariate presentation have a common set of tail
exponents, with at most as many elements as the original support. -/
theorem uniIn_support_envelope {F : Type} [Field F] {n s d : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) (hp : InP s d p) :
    ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧ (∀ μ ∈ A, ∀ j, μ j ≤ d) ∧
      ∀ k, ((uniIn i p).coeff k).support ⊆ A := by
  classical
  let f := (Equiv.optionSubtypeNe i).symm
  let e : {k : Fin n // k ≠ i} → Fin n := Subtype.val
  let drop (μ : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
    Finsupp.mapDomain e (Finsupp.some (Finsupp.mapDomain f μ))
  refine ⟨p.support.image drop, Finset.card_image_le.trans hp.1, ?_, ?_⟩
  · intro μ hμ j
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hμ
    by_cases hj : j = i
    · subst j
      have hi : i ∉ Set.range e := by
        rintro ⟨u, hu⟩
        exact u.property hu
      simp only [drop, Finsupp.mapDomain_of_notMem_range _ _ hi, Nat.zero_le]
    · have hj' : f j = some ⟨j, hj⟩ := Equiv.optionSubtypeNe_symm_of_ne hj
      change drop a (e ⟨j, hj⟩) ≤ d
      dsimp only [drop]
      rw [Finsupp.mapDomain_apply Subtype.val_injective, Finsupp.some_apply, ← hj',
        Finsupp.mapDomain_apply f.injective]
      exact (monomial_le_degreeOf j ha).trans (hp.2 j)
  · intro k
    rw [uniIn_eq_map_splitAt, Polynomial.coeff_map]
    change (rename e ((splitAt i p).coeff k)).support ⊆ _
    rw [support_rename_of_injective Subtype.val_injective]
    intro μ hμ
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hμ
    have hb' : b.optionElim k ∈ (rename f p).support :=
      (mem_support_coeff_optionEquivLeft F).mp hb
    rw [support_rename_of_injective f.injective] at hb'
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb'
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    change Finsupp.mapDomain e (Finsupp.some (Finsupp.mapDomain f a)) = Finsupp.mapDomain e b
    rw [hab, Finsupp.some_optionElim]

theorem revGen_eq_map_uniIn {F : Type} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    aeval (revGen n m q α β i) p = (uniIn i p).map (bind₁ (ksGen n m q α β)).toRingHom := by
  change aeval (revGen n m q α β i) p =
    ((Polynomial.mapAlgHom (bind₁ (ksGen n m q α β))).comp
      (aeval (fun k : Fin n => if k = i then Polynomial.X else Polynomial.C (X k)))) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = i <;> simp [revGen, hk]

theorem leadingCoeff_uniIn_inP {F : Type} [Field F] {n s d : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) (hp : InP s d p) :
    InP s d (uniIn i p).leadingCoeff := by
  obtain ⟨A, hA, hdeg, hs⟩ := uniIn_support_envelope i p hp
  refine ⟨(Finset.card_le_card (hs _)).trans hA, ?_⟩
  intro j
  rw [degreeOf_le_iff]
  exact fun μ hμ => hdeg μ (hs _ hμ) j

theorem aeval_revGen_degree_of_hit {F : Type} [Field F] {n m q s d : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n)
    (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hpP : InP s d p)
    (hit : ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → InP s d f → bind₁ (ksGen n m q α β) f ≠ 0) :
    (aeval (revGen n m q α β i) p).natDegree = (uniIn i p).natDegree ∧
      aeval (revGen n m q α β i) p ≠ 0 := by
  have hU : uniIn i p ≠ 0 := by
    intro h
    apply hp
    apply uniIn_injective i
    simpa [uniIn] using h
  have hlead := hit _ (Polynomial.leadingCoeff_ne_zero.mpr hU) (leadingCoeff_uniIn_inP i p hpP)
  rw [revGen_eq_map_uniIn]
  refine ⟨Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlead, ?_⟩
  intro h
  apply hlead
  have hc := congrArg (fun r : Polynomial (MvPolynomial (Fin 4) F) =>
      r.coeff (uniIn i p).natDegree) h
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
  exact hc

end SparseRatInterp

end

section -- SparseDeterminant


set_option autoImplicit false

open scoped BigOperators
open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

/-- One exponent choice per column accounts for all determinant monomials. -/
theorem claim_3_3_minor_bounds {F : Type} [Field F] (n a b s d : ℕ)
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) F))
    (hcol : ∀ j : Fin b, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧ ∀ r : Fin a, (M r j).support ⊆ A) :
    ∀ (k : ℕ) (ρ : Fin k → Fin a) (κ : Fin k → Fin b),
      IsSparse (s ^ k) (M.submatrix ρ κ).det ∧ IndDegLE (k * d) (M.submatrix ρ κ).det := by
  classical
  intro k ρ κ
  choose A hAcard hAdeg hAsupport using hcol
  let B : Fin k → Finset (Fin n →₀ ℕ) := fun j => A (κ j)
  let N := M.submatrix ρ κ
  let rowTerm (j : Fin k) (e : Fin n →₀ ℕ) (i : Fin k) : MvPolynomial (Fin n) F :=
    monomial e (coeff e (M (ρ i) (κ j)))
  let Q (μ : Fin k → Fin n →₀ ℕ) : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun j i => coeff (μ j) (M (ρ i) (κ j))
  have hrows : N.transpose = (fun j => ∑ e ∈ B j, rowTerm j e) := by
    apply Matrix.ext
    intro j i
    change M (ρ i) (κ j) = (∑ e ∈ B j, rowTerm j e) i
    rw [Finset.sum_apply]
    refine (MvPolynomial.as_sum _).trans (Finset.sum_subset (hAsupport (κ j) (ρ i)) ?_)
    intro e _ he
    change monomial e (coeff e (M (ρ i) (κ j))) = 0
    rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
  have hfactor (μ : Fin k → Fin n →₀ ℕ) :
      (Matrix.of fun j => rowTerm j (μ j)).det = monomial (∑ j, μ j) (Q μ).det := by
    let R : F →+* MvPolynomial (Fin n) F := MvPolynomial.C
    have hM : (Matrix.of fun j => rowTerm j (μ j)) =
        Matrix.of (fun j i => monomial (μ j) (1 : F) * (R.mapMatrix (Q μ)) j i) := by
      apply Matrix.ext
      intro j i
      change monomial (μ j) (coeff (μ j) (M (ρ i) (κ j))) =
        monomial (μ j) (1 : F) * C (coeff (μ j) (M (ρ i) (κ j)))
      rw [mul_comm, C_mul_monomial, mul_one]
    rw [hM, Matrix.det_mul_column, ← R.map_det, mul_comm]
    exact (monomial_sum_index Finset.univ μ (Q μ).det).symm
  have hexpand : N.det =
      ∑ μ ∈ Fintype.piFinset B, monomial (∑ j, μ j) (Q μ).det := by
    rw [← Matrix.det_transpose N]
    change Matrix.detRowAlternating.toMultilinearMap N.transpose = _
    rw [hrows, MultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl (fun μ _ => hfactor μ)
  have hsupport : N.det.support ⊆ (Fintype.piFinset B).image (fun μ => ∑ j, μ j) := by
    rw [hexpand]
    intro e he
    obtain ⟨μ, hμ, heμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heμ)
    exact Finset.mem_image.mpr ⟨μ, hμ, heq.symm⟩
  refine ⟨?_, ?_⟩
  · change N.det.support.card ≤ s ^ k
    calc
      N.det.support.card ≤ ((Fintype.piFinset B).image (fun μ => ∑ j, μ j)).card :=
        Finset.card_le_card hsupport
      _ ≤ (Fintype.piFinset B).card := Finset.card_image_le
      _ = ∏ j : Fin k, (B j).card := Fintype.card_piFinset _
      _ ≤ ∏ _j : Fin k, s := Finset.prod_le_prod' (fun j _ => hAcard (κ j))
      _ = s ^ k := by simp
  · intro i
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro e he
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (hsupport he)
    rw [Finsupp.finsetSum_apply]
    calc
      (∑ j : Fin k, μ j i) ≤ ∑ _j : Fin k, d :=
        Finset.sum_le_sum (fun j _ => hAdeg (κ j) (μ j) (Fintype.mem_piFinset.mp hμ j) i)
      _ = k * d := by simp

#print axioms claim_3_3_minor_bounds

end SparseRatInterp

end

section -- SparseRankCertificate


set_option autoImplicit false

private theorem sparseRank_selectLinearIndependent
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    (v : ι → V) {r : ℕ}
    (h : Module.finrank K (Submodule.span K (Set.range v)) = r) :
    ∃ f : Fin r → ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨ι', f, hf, hspan, hind⟩ := exists_linearIndependent' K v
  letI : Finite ι' := Finite.of_injective f hf
  letI : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = r := by
    rw [← finrank_span_eq_card hind, hspan, h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨f ∘ e, hind.comp e e.injective⟩

private theorem sparseRank_existsNonzeroMinor
    {K : Type*} [Field K] {a b r : ℕ} (A : Matrix (Fin a) (Fin b) K) (hr : A.rank = r) :
    ∃ (ρ : Fin r → Fin a) (κ : Fin r → Fin b), (A.submatrix ρ κ).det ≠ 0 := by
  obtain ⟨κ, hk⟩ := sparseRank_selectLinearIndependent A.col
    ((Matrix.rank_eq_finrank_span_cols A).symm.trans hr)
  let C := A.submatrix (id : Fin a → Fin a) κ
  have hcol : LinearIndependent K C.col := hk
  have hc : C.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol, Fintype.card_fin]
  obtain ⟨ρ, hρ⟩ := sparseRank_selectLinearIndependent C.row
    ((Matrix.rank_eq_finrank_span_row C).symm.trans hc)
  have hrow : LinearIndependent K (A.submatrix ρ κ).row := hρ
  exact ⟨ρ, κ, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrow)).ne_zero⟩

private theorem sparseRank_det_map
    {R S : Type*} [CommRing R] [CommRing S] {a b k : ℕ}
    (M : Matrix (Fin a) (Fin b) R) (f : R →+* S)
    (ρ : Fin k → Fin a) (κ : Fin k → Fin b) :
    ((M.map f).submatrix ρ κ).det = f (M.submatrix ρ κ).det :=
  (f.map_det (M.submatrix ρ κ)).symm

/-- A maximal nonzero minor over a domain certifies the fraction-field rank at every
specialization to a field in which the minor stays nonzero. -/
theorem sparseRank_certificate
    {R : Type*} [CommRing R] [IsDomain R] {a b r : ℕ}
    (M : Matrix (Fin a) (Fin b) R)
    (hr : (M.map (algebraMap R (FractionRing R))).rank = r) :
    ∃ (ρ : Fin r → Fin a) (κ : Fin r → Fin b),
      (M.submatrix ρ κ).det ≠ 0 ∧
      ∀ (L : Type*) [Field L] (σ : R →+* L),
        σ (M.submatrix ρ κ).det ≠ 0 → (M.map σ).rank = r := by
  let i := algebraMap R (FractionRing R)
  obtain ⟨ρ, κ, hnz⟩ := sparseRank_existsNonzeroMinor (M.map i) hr
  refine ⟨ρ, κ, ?_, ?_⟩
  · intro h
    exact hnz (by rw [sparseRank_det_map, h, map_zero])
  intro L _ σ hσ
  have hdet : ((M.map σ).submatrix ρ κ).det ≠ 0 := by
    rwa [sparseRank_det_map]
  have hlower := Matrix.rank_submatrix_le (M.map σ) ρ κ
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hlower
  refine le_antisymm ?_ hlower
  obtain ⟨ρ', κ', hs⟩ := sparseRank_existsNonzeroMinor (M.map σ) rfl
  have hraw : (M.submatrix ρ' κ').det ≠ 0 := by
    intro h
    exact hs (by rw [sparseRank_det_map, h, map_zero])
  have hfrac : ((M.map i).submatrix ρ' κ').det ≠ 0 := by
    rw [sparseRank_det_map]
    exact fun h => hraw (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hle := Matrix.rank_submatrix_le (M.map i) ρ' κ'
  have hi : (M.map i).rank = r := hr
  rwa [Matrix.rank_of_det_ne_zero hfrac, Fintype.card_fin, hi] at hle

#print axioms sparseRank_certificate

end

section -- SparseRankCoprime


set_option autoImplicit false

namespace SparseRatInterp

/-- Full row rank of the shifted coefficient matrix expresses the constant polynomial
as a linear combination of the shifts, so every common divisor is a unit. -/
theorem joint_coprime_of_coeff_rank
    {K : Type*} [Field K] {N δ : ℕ}
    (f : Fin N → Polynomial K) (hδ : 1 ≤ δ)
    (hdeg : ∀ j, (f j).natDegree ≤ δ)
    (hr : (Matrix.of (fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) =>
      (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff (r : ℕ))).rank = 2 * δ) :
    ∀ c : Polynomial K, (∀ j, c ∣ f j) → IsUnit c := by
  let q (c : Fin N × Fin δ) : Polynomial K := Polynomial.X ^ (c.2 : ℕ) * f c.1
  let B : Matrix (Fin (2 * δ)) (Fin N × Fin δ) K :=
    Matrix.of fun r c => (q c).coeff (r : ℕ)
  have hrange : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change B.rank = Module.finrank K (Fin (2 * δ) → K)
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hr
  obtain ⟨u, hu⟩ := (LinearMap.range_eq_top.mp hrange)
    (fun r : Fin (2 * δ) => (1 : Polynomial K).coeff (r : ℕ))
  have hrepresentation :
      ∑ c : Fin N × Fin δ, Polynomial.C (u c) * q c = 1 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
    by_cases hi : i < 2 * δ
    · have hui := congrFun hu ⟨i, hi⟩
      simpa only [B, Matrix.coe_mulVecLin, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]
        using hui
    · have hzero (c : Fin N × Fin δ) : (q c).coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine Polynomial.natDegree_mul_le.trans_lt ?_
        have hc := c.2.isLt
        rw [Polynomial.natDegree_X_pow]
        have hj := hdeg c.1
        omega
      have hone : (1 : Polynomial K).coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Polynomial.natDegree_one]
        omega
      simp only [hzero, hone, mul_zero, Finset.sum_const_zero]
  intro c hc
  apply isUnit_of_dvd_one
  rw [← hrepresentation]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (hc j.1) (Polynomial.X ^ (j.2 : ℕ))) (Polynomial.C (u j))

#print axioms joint_coprime_of_coeff_rank

end SparseRatInterp

end

section -- SparseUniJointCertificate


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

theorem uniIn_joint_coprime_certificate {E : Type} [Field E] (n s d N : ℕ) (i : Fin n)
    (f : Fin N → MvPolynomial (Fin n) E) (hf : ∀ j, InP s d (f j))
    (hgcd : ∀ c : Polynomial (FractionRing (MvPolynomial (Fin n) E)),
      (∀ j, c ∣ (uniIn i (f j)).map
        (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)))) →
      IsUnit c)
    (δ : ℕ) (hδ : δ = Finset.univ.sup fun j => (uniIn i (f j)).natDegree)
    (hδ1 : 1 ≤ δ) :
    ∃ Φ : MvPolynomial (Fin n) E, Φ ≠ 0 ∧ IsSparse (s ^ (2 * δ)) Φ ∧ IndDegLE (2 * δ * d) Φ ∧
      ∀ (L : Type) [Field L] (σ : MvPolynomial (Fin n) E →+* L), σ Φ ≠ 0 →
        ∀ c : Polynomial L, (∀ j, c ∣ (uniIn i (f j)).map σ) → IsUnit c := by
  let R := MvPolynomial (Fin n) E
  let p (j : Fin N) : Polynomial R := uniIn i (f j)
  let jIndex : Fin (N * δ) ≃ Fin N × Fin δ := finProdFinEquiv.symm
  let M : Matrix (Fin (2 * δ)) (Fin (N * δ)) R :=
    Matrix.of fun i j => (Polynomial.X ^ ((jIndex j).2 : ℕ) * p (jIndex j).1).coeff i
  have hmapping {L : Type} [Field L] (σ : R →+* L) :
      (M.map σ).rank = (Matrix.of fun (i : Fin (2 * δ)) (j : Fin N × Fin δ) =>
        (Polynomial.X ^ (j.2 : ℕ) * (p j.1).map σ).coeff i).rank := by
    let B : Matrix (Fin (2 * δ)) (Fin N × Fin δ) L :=
      Matrix.of fun i j => (Polynomial.X ^ (j.2 : ℕ) * (p j.1).map σ).coeff i
    have he : M.map σ = B.submatrix (Equiv.refl _) jIndex := by
      ext i j
      change σ ((Polynomial.X ^ ((jIndex j).2 : ℕ) * p (jIndex j).1).coeff i) =
        (Polynomial.X ^ ((jIndex j).2 : ℕ) * (p (jIndex j).1).map σ).coeff i
      rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [he, Matrix.rank_submatrix]
  have hδmap : δ = Finset.univ.sup fun j =>
      ((p j).map (algebraMap R (FractionRing R))).natDegree := by
    simpa only [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)),
      p, R] using hδ
  have hR : (M.map (algebraMap R (FractionRing R))).rank = 2 * δ :=
    (hmapping _).trans (replayed_claim32 N δ (fun j => (p j).map (algebraMap R (FractionRing R))) hgcd hδmap hδ1)
  have hcol : ∀ j : Fin (N * δ), ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧ ∀ i : Fin (2 * δ), (M i j).support ⊆ A := by
    intro j
    obtain ⟨A, hA, hD, hsupport⟩ := uniIn_support_envelope i (f (jIndex j).1) (hf (jIndex j).1)
    refine ⟨A, hA, hD, fun r => ?_⟩
    change ((Polynomial.X ^ ((jIndex j).2 : ℕ) * p (jIndex j).1).coeff (r : ℕ)).support ⊆ A
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hsupport _
    · simp
  obtain ⟨ρ, κ, hne, hcert⟩ := sparseRank_certificate M hR
  obtain ⟨hs, hd⟩ := claim_3_3_minor_bounds n (2 * δ) (N * δ) s d M hcol (2 * δ) ρ κ
  refine ⟨(M.submatrix ρ κ).det, hne, hs, hd, ?_⟩
  intro L _ σ hσ
  have hdeg (j : Fin N) : (p j).natDegree ≤ δ := by
    rw [hδ]
    exact Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ j)
  have hσrank := (hmapping σ).symm.trans (hcert L σ hσ)
  exact joint_coprime_of_coeff_rank (fun j => (p j).map σ) hδ1
    (fun j => Polynomial.natDegree_map_le.trans (hdeg j)) hσrank

end SparseRatInterp

#print axioms SparseRatInterp.uniIn_joint_coprime_certificate

end

section -- SparseGeneratorSpecialize


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- Fix the KS interpolation node and set the selector variable to one,
leaving only the power parameter as a univariate indeterminate. -/
noncomputable def ksLine {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (j : Fin m) : Fin 4 → Polynomial F :=
  ![Polynomial.X, Polynomial.C (α j), 0, 1]

theorem ksGen_aeval_line {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (j : Fin m) (k : Fin n) :
    MvPolynomial.aeval (ksLine α j) (ksGen n m q α β k) =
      Polynomial.X ^ (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q) := by
  classical
  have hnode (i : Fin m) :
      MvPolynomial.aeval (ksLine α j)
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 4) F) (Lagrange.basis Finset.univ α i)) =
        if i = j then 1 else 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (Polynomial.C (α j)) (Lagrange.basis Finset.univ α i) = _
    rw [← Polynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    by_cases hij : i = j
    · subst i
      rw [Lagrange.eval_basis_self hα.injOn (Finset.mem_univ j), map_one, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), map_zero, if_neg hij]
  have hzero : ksLine α j 0 = Polynomial.X := rfl
  have hthree : ksLine α j 3 = 1 := rfl
  unfold ksGen
  simp only [map_sum, map_mul, map_add, map_sub, map_one, map_pow,
    MvPolynomial.aeval_X, hthree, sub_self, mul_zero, add_zero, mul_one, hzero, hnode]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, zero_mul]
  · simp

/-- Setting the Shpilka–Volkovich power variable to zero recovers the
four-seed Klivans–Spielman generator. -/
noncomputable def dropSV {F : Type*} [Field F] (j : Fin 6) : MvPolynomial (Fin 4) F :=
  if hj : (j : ℕ) < 4 then X ⟨j.val, hj⟩ else 0

theorem gen_aeval_dropSV {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (k : Fin n) :
    MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F) (gen n m q α β γ k) =
      ksGen n m q α β k := by
  have he : (dropSV : Fin 6 → MvPolynomial (Fin 4) F) ∘
      Fin.castLE (by norm_num : 4 ≤ 6) = X := by
    funext i
    change (if h : (i : ℕ) < 4 then X ⟨i.val, h⟩ else 0) = X i
    rw [dif_pos i.isLt]
  have h4 : (dropSV (F := F) 4 : MvPolynomial (Fin 4) F) = 0 := rfl
  unfold gen
  rw [map_add, MvPolynomial.aeval_rename, he, MvPolynomial.aeval_X_left_apply]
  simp only [svGen, map_mul, MvPolynomial.aeval_X, h4, mul_zero, add_zero]

theorem bind_gen_ne_zero_of_bind_ksGen_ne_zero {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (f : MvPolynomial (Fin n) F)
    (hf : bind₁ (ksGen n m q α β) f ≠ 0) :
    bind₁ (gen n m q α β γ) f ≠ 0 := by
  intro hz
  apply hf
  have hv := congrArg (MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simpa only [gen_aeval_dropSV, MvPolynomial.bind₁] using hv

end SparseRatInterp

#print axioms SparseRatInterp.ksGen_aeval_line
#print axioms SparseRatInterp.gen_aeval_dropSV
#print axioms SparseRatInterp.bind_gen_ne_zero_of_bind_ksGen_ne_zero

end

section -- SparsePowerProbe


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- A monomial goes to its ordinary weighted degree under a power substitution. -/
theorem monomial_aeval_power {F : Type*} [Field F] {n : ℕ} (w : Fin n → ℕ)
    (a : Fin n →₀ ℕ) (c : F) :
    MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) (monomial a c) =
      Polynomial.C c * Polynomial.X ^ (∑ k : Fin n, a k * w k) := by
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [← pow_mul, Nat.mul_comm]

/-- Separating the exponents of one support suffices to detect that polynomial. -/
theorem power_probe_ne_zero {F : Type*} [Field F] {n : ℕ} (w : Fin n → ℕ)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0)
    (hsep : Set.InjOn (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * w k)
      (f.support : Set (Fin n →₀ ℕ))) :
    MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) f ≠ 0 := by
  classical
  let e (a : Fin n →₀ ℕ) := ∑ k : Fin n, a k * w k
  let P := MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) f
  have hP : P = ∑ a ∈ f.support, Polynomial.C (f.coeff a) * Polynomial.X ^ e a := by
    unfold P
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => monomial_aeval_power w a (f.coeff a)
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hf
  have hcoeff : P.coeff (e a) = f.coeff a := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro b hb hba
      have hab : e a ≠ e b := fun h => hba ((hsep ha hb h).symm)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hab]
    · exact fun h => (h ha).elim
  intro hz
  have hzero : P = 0 := hz
  exact (MvPolynomial.mem_support_iff.mp ha) (by simpa only [hzero, Polynomial.coeff_zero] using hcoeff.symm)

theorem bind_ksGen_ne_zero_of_separating_line {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (j : Fin m)
    (hsep : Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q))
      (f.support : Set (Fin n →₀ ℕ))) :
    bind₁ (ksGen n m q α β) f ≠ 0 := by
  intro hz
  have hv := congrArg (MvPolynomial.aeval (ksLine α j)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simp only [ksGen_aeval_line n m q α β hα j] at hv
  exact power_probe_ne_zero _ f hf hsep hv

end SparseRatInterp

#print axioms SparseRatInterp.monomial_aeval_power
#print axioms SparseRatInterp.power_probe_ne_zero
#print axioms SparseRatInterp.bind_ksGen_ne_zero_of_separating_line

end

section -- SparseSeparator


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

private noncomputable def exponentDifference {n : ℕ} (q : ℕ) (a b : Fin n →₀ ℕ) :
    Polynomial (ZMod q) :=
  ∑ k : Fin n, Polynomial.monomial (k.val + 1) ((a k : ZMod q) - (b k : ZMod q))

private theorem exponentDifference_ne_zero {n q : ℕ} {a b : Fin n →₀ ℕ}
    (ha : ∀ k, a k < q) (hb : ∀ k, b k < q) (hab : a ≠ b) :
    exponentDifference q a b ≠ 0 := by
  classical
  intro h
  apply hab
  ext k
  have hc : (exponentDifference q a b).coeff (k.val + 1) =
      (a k : ZMod q) - (b k : ZMod q) := by
    rw [exponentDifference, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k, Polynomial.coeff_monomial_same]
    · intro j _ hj
      apply Polynomial.coeff_monomial_of_ne
      intro he
      exact hj (Fin.ext (by omega))
    · simp
  rw [h, Polynomial.coeff_zero] at hc
  have hz : (a k : ZMod q) = (b k : ZMod q) := sub_eq_zero.mp hc.symm
  exact (ZMod.val_natCast_of_lt (ha k)).symm.trans
    ((congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt (hb k)))

private theorem exponentDifference_natDegree_le {n q : ℕ} (a b : Fin n →₀ ℕ) :
    (exponentDifference q a b).natDegree ≤ n := by
  classical
  unfold exponentDifference
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact Polynomial.natDegree_monomial_le _ |>.trans (Nat.succ_le_of_lt k.isLt)

private theorem exponentDifference_eval_of_collision {n m q : ℕ} (a b : Fin n →₀ ℕ)
    (j : Fin m)
    (h : (∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)) =
      ∑ k : Fin n, b k * ((j.val + 1) ^ (k.val + 1) % q)) :
    (exponentDifference q a b).eval ((j.val + 1 : ℕ) : ZMod q) = 0 := by
  have hz := congrArg (fun c : ℕ => (c : ZMod q)) h
  push_cast at hz
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hz
  simp only [exponentDifference, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Nat.cast_add, Nat.cast_one, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact hz

/-- The ordered distinct pairs exclude a diagonal pair, so the union of their collision sets
contains fewer than `n * A.card ^ 2` evaluation indices. -/
theorem exists_ks_exponent_injOn_of_card {n m q : ℕ} (A : Finset (Fin n →₀ ℕ))
    (hA : A.Nonempty) (hn : 0 < n) (hcount : n * A.card ^ 2 ≤ m) (hmq : m ≤ q)
    (hq : q.Prime) (hdigits : ∀ a ∈ A, ∀ k, a k < q) :
    ∃ j : Fin m, Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑A : Set (Fin n →₀ ℕ)) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let x : Fin m ↪ ZMod q := ⟨fun j => ((j.val + 1 : ℕ) : ZMod q), by
    intro i j h
    apply Fin.ext
    change ((i.val + 1 : ℕ) : ZMod q) = ((j.val + 1 : ℕ) : ZMod q) at h
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    have hi : i.val + 1 ≤ q := i.isLt.trans_le hmq
    have hj : j.val + 1 ≤ q := j.isLt.trans_le hmq
    rcases hi.lt_or_eq with hi | hi <;> rcases hj.lt_or_eq with hj | hj
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      omega
    · rw [Nat.mod_eq_of_lt hi, hj, Nat.mod_self] at hmod
      omega
    · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod
      omega
    · omega⟩
  let wt (j : Fin m) (a : Fin n →₀ ℕ) : ℕ :=
    ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)
  let pairs := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let bad (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : Finset (Fin m) :=
    Finset.univ.filter (fun j => wt j p.1 = wt j p.2)
  have hbad : ∀ p ∈ pairs, (bad p).card ≤ n := by
    intro p hp
    have hpair := Finset.mem_filter.mp hp
    have hmem := Finset.mem_product.mp hpair.1
    let P := exponentDifference q p.1 p.2
    have hP : P ≠ 0 := exponentDifference_ne_zero
      (hdigits _ hmem.1) (hdigits _ hmem.2) hpair.2
    have hmap : ((bad p).map x).card ≤ P.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hy)
      apply (Polynomial.mem_roots hP).mpr
      exact exponentDifference_eval_of_collision p.1 p.2 j (Finset.mem_filter.mp hj).2
    rw [Finset.card_map] at hmap
    exact hmap.trans (exponentDifference_natDegree_le p.1 p.2)
  have hpairs : pairs.card < A.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    obtain ⟨a, ha⟩ := hA
    intro he
    have hmem : (a, a) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha, ha⟩
    rw [← he] at hmem
    exact (Finset.mem_filter.mp hmem).2 rfl
  have htotal : (pairs.biUnion bad).card < (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      (pairs.biUnion bad).card ≤ pairs.card * n :=
        Finset.card_biUnion_le_card_mul _ _ _ hbad
      _ < A.card ^ 2 * n := Nat.mul_lt_mul_of_pos_right hpairs hn
      _ ≤ m := by simpa only [Nat.mul_comm] using hcount
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨j, ?_⟩
  intro a ha b hb he
  by_contra hab
  apply hj
  exact Finset.mem_biUnion.mpr ⟨(a, b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩

#print axioms exists_ks_exponent_injOn_of_card

end SparseRatInterp

end

section -- SparseSeparatorInP


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

/-- A nonzero sparse polynomial admits a KS index whose integer weights distinguish
its support. The prime can be any prime at least the number of indices. -/
theorem exists_ks_exponent_injOn {F : Type*} [CommSemiring F] {n s d q : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hp : InP s d f)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q) :
    ∃ j : Fin (ksM n s d), Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑f.support : Set (Fin n →₀ ℕ)) := by
  have hprod : 0 < n * d * s := by
    by_contra! h
    have hz : n * d * s = 0 := Nat.eq_zero_of_le_zero h
    simp [ksM, hz] at hm
  have hnd : 0 < n * d := Nat.pos_of_mul_pos_right hprod
  have hs : 0 < s := Nat.pos_of_mul_pos_left hprod
  have hn : 0 < n := Nat.pos_of_mul_pos_right hnd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hnd
  have hnd_ge_n : n ≤ n * d := Nat.le_mul_of_pos_right n hd
  have hnd_ge_d : d ≤ n * d := Nat.le_mul_of_pos_left d hn
  have hN : n * d ≤ n * d * s := Nat.le_mul_of_pos_right _ hs
  have hd_le : d ≤ n * d * s := hnd_ge_d.trans hN
  have hdq : d < q := by
    by_cases hd1 : d = 1
    · simpa [hd1] using hq.one_lt
    · have hdsq : d * d ≤ ksM n s d := by
        simpa only [ksM, pow_two] using Nat.mul_le_mul hd_le hd_le
      have hdlt : d < d * d := by
        have h := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) hd
        simpa using h
      exact hdlt.trans_le (hdsq.trans hmq)
  have hsparse : f.support.card ≤ s := hp.1
  have hn2 : n ≤ (n * d) ^ 2 := by
    rw [pow_two]
    exact hnd_ge_n.trans (Nat.le_mul_of_pos_right _ hnd)
  have hcount : n * f.support.card ^ 2 ≤ ksM n s d := by
    calc
      n * f.support.card ^ 2 ≤ (n * d) ^ 2 * s ^ 2 := by gcongr
      _ = ksM n s d := by simp only [ksM, mul_pow]
  apply exists_ks_exponent_injOn_of_card f.support (MvPolynomial.support_nonempty.mpr hf)
    hn hcount hmq hq
  intro a ha k
  exact ((MvPolynomial.le_degreeOf_of_mem_support k ha).trans (hp.2 k)).trans_lt hdq

#print axioms exists_ks_exponent_injOn

end SparseRatInterp

end

section -- SparseKSMain


namespace SparseRatInterp

open MvPolynomial

/-- The KS substitution detects each nonzero sparse polynomial by one
monomial-separating power line selected from the original seed grid. -/
theorem ks_hit {F : Type*} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hm : 0 < ksM n s d) (hmq : ksM n s d ≤ q)
    (α : Fin (ksM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) (hp : InP s d g) :
    bind₁ (ksGen n (ksM n s d) q α β) g ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ks_exponent_injOn hg hp hm hq hmq
  exact bind_ksGen_ne_zero_of_separating_line α β hα g hg j hj

end SparseRatInterp

#print axioms SparseRatInterp.ks_hit

end

section -- SparseParamHit


set_option autoImplicit false

namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- The prime-range hypothesis forces positive input degree because the seed
grid is empty when the degree bound is zero. -/
theorem paramM_pos_degree (n s d q : ℕ) (hq : q.Prime)
    (hq2 : q ≤ 2 * paramM n s d) : 0 < d := by
  by_contra! hd
  have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
  have hq0 : q ≤ 0 := by simpa [paramM, hd0] using hq2
  exact (Nat.not_lt_of_ge hq0) hq.pos

/-- A minor of order at most twice the input individual-degree bound stays
inside the sparse class of the fixed seed grid in equation (4). -/
theorem hitmap {F : Type} [Field F] (n s d q : ℕ) (hq : q.Prime)
    (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    {r : ℕ} (hr : r ≤ 2 * d) (Φ : MvPolynomial (Fin n) F) (hΦ : Φ ≠ 0)
    (hSparse : IsSparse (s ^ r) Φ) (hDeg : IndDegLE (r * d) Φ) :
    aeval (ksGen n (paramM n s d) q α β) Φ ≠ 0 := by
  have hd := paramM_pos_degree n s d q hq hq2
  have hm : 0 < paramM n s d := by
    have hqpos := hq.pos
    omega
  have hs : 0 < s := by
    by_contra! h
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero h
    have hExp : 2 * d ≠ 0 := by omega
    simp [paramM, hs0, zero_pow hExp] at hm
  have hSparse' : IsSparse (s ^ (2 * d)) Φ :=
    hSparse.trans (Nat.pow_le_pow_right hs hr)
  have hDegreeBound : r * d ≤ 2 * d ^ 2 := by
    calc
      r * d ≤ (2 * d) * d := Nat.mul_le_mul_right d hr
      _ = 2 * d ^ 2 := by ring
  have hP : InP (s ^ (2 * d)) (2 * d ^ 2) Φ :=
    ⟨hSparse', fun i => (hDeg i).trans hDegreeBound⟩
  exact ks_hit n (s ^ (2 * d)) (2 * d ^ 2) q hq hm hmq α β hα Φ hΦ hP

/-- The same fixed grid detects the nonzero sparse leading coefficients of
the input polynomials. -/
theorem hitmap_inP {F : Type} [Field F] (n s d q : ℕ) (hq : q.Prime)
    (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (hP : InP s d f) :
    aeval (ksGen n (paramM n s d) q α β) f ≠ 0 := by
  have hd := paramM_pos_degree n s d q hq hq2
  exact hitmap n s d q hq hmq hq2 α β hα (r := 1) (by omega) f hf
    (by simpa only [pow_one] using hP.1) (by simpa only [one_mul] using hP.2)

end SparseRatInterp

#print axioms SparseRatInterp.hitmap
#print axioms SparseRatInterp.hitmap_inP

end

section -- SparseHyb


set_option autoImplicit false

namespace SparseRatInterp

open MvPolynomial

/-- The diagonal specialization identifying the two copies of each KS seed. -/
private def hybridDiagonal (j : Fin 8) : Fin 4 :=
  ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Setting both hybrid seeds equal gives the original KS substitution. -/
theorem hybH_aeval_diagonal {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β : Fin n → F) (i : ℕ) (p : MvPolynomial (Fin n) F) :
    aeval (X ∘ hybridDiagonal) (bind₁ (hybH n m q α β i) p) =
      bind₁ (ksGen n m q α β) p := by
  have hy : (X ∘ hybridDiagonal : Fin 8 → MvPolynomial (Fin 4) F) ∘
      Fin.castLE (by decide : 4 ≤ 8) = X := by
    funext j
    change X (hybridDiagonal (Fin.castLE (by decide : 4 ≤ 8) j)) = X j
    congr 1
    apply Fin.ext
    change j.val % 4 = j.val
    exact Nat.mod_eq_of_lt j.isLt
  have hz : (X ∘ hybridDiagonal : Fin 8 → MvPolynomial (Fin 4) F) ∘
      (Fin.natAdd 4 : Fin 4 → Fin 8) = X := by
    funext j
    change X (hybridDiagonal (Fin.natAdd 4 j)) = X j
    congr 1
    apply Fin.ext
    change (4 + j.val) % 4 = j.val
    have := j.isLt
    omega
  have hcoord (j : Fin n) :
      aeval (X ∘ hybridDiagonal : Fin 8 → MvPolynomial (Fin 4) F)
        (hybH n m q α β i j) = ksGen n m q α β j := by
    by_cases hj : j.val < i
    · rw [hybH, if_pos hj, ksY, aeval_rename, hy, aeval_X_left_apply]
    · rw [hybH, if_neg hj, ksZ, aeval_rename, hz, aeval_X_left_apply]
  rw [aeval_bind₁]
  simp only [hcoord, bind₁]

/-- Every polynomial detected by KS is detected by each hybrid. -/
theorem hybH_bind_ne_zero_of_ks_bind_ne_zero {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β : Fin n → F) (i : ℕ) (p : MvPolynomial (Fin n) F)
    (hks : bind₁ (ksGen n m q α β) p ≠ 0) :
    bind₁ (hybH n m q α β i) p ≠ 0 := by
  intro hz
  apply hks
  rw [← hybH_aeval_diagonal n m q α β i p, hz, map_zero]

/-- The coordinate-revived hybrid is the coefficient substitution in the
univariate presentation that isolates the revived coordinate. -/
theorem hybR_eq_map_uniIn {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    aeval (hybR n m q α β i) p =
      (uniIn i p).map (bind₁ (hybH n m q α β i)).toRingHom := by
  let isolate : MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin n) F) :=
    aeval (fun k : Fin n => if k = i then Polynomial.X else Polynomial.C (X k))
  change aeval (hybR n m q α β i) p =
    ((Polynomial.mapAlgHom (bind₁ (hybH n m q α β i))).comp isolate) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hki : k < i
  · have hne : k ≠ i := ne_of_lt hki
    have hk : k.val < i.val := hki
    simp [hybR, hybH, isolate, hki, hne, hk]
  · by_cases heq : k = i
    · subst k
      simp [hybR, isolate]
    · have hk : ¬k.val < i.val := hki
      simp [hybR, hybH, isolate, hki, heq, hk]

/-- Evaluating the revived coordinate in the second seed gives the hybrid
whose split occurs before the revived coordinate. -/
theorem hybR_aeval_ksZ {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    Polynomial.aeval (ksZ n m q α β i) (aeval (hybR n m q α β i) p) =
      bind₁ (hybH n m q α β i) p := by
  change (((Polynomial.aeval (ksZ n m q α β i)).restrictScalars F).comp
    (aeval (hybR n m q α β i))) p = bind₁ (hybH n m q α β i) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hki : k < i
  · have hk : k.val < i.val := hki
    simp [hybR, hybH, hki, hk]
  · by_cases heq : k = i
    · subst k
      simp [hybR, hybH]
    · have hk : ¬k.val < i.val := hki
      simp [hybR, hybH, hki, heq, hk]

/-- A polynomial hit by KS remains nonzero even with one coordinate revived. -/
theorem hybR_aeval_ne_zero_of_ks_bind_ne_zero {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n) (p : MvPolynomial (Fin n) F)
    (hks : bind₁ (ksGen n m q α β) p ≠ 0) :
    aeval (hybR n m q α β i) p ≠ 0 := by
  intro hz
  apply hybH_bind_ne_zero_of_ks_bind_ne_zero n m q α β i p hks
  rw [← hybR_aeval_ksZ α β i p, hz, map_zero]

end SparseRatInterp

#print axioms SparseRatInterp.hybH_aeval_diagonal
#print axioms SparseRatInterp.hybH_bind_ne_zero_of_ks_bind_ne_zero
#print axioms SparseRatInterp.hybR_eq_map_uniIn
#print axioms SparseRatInterp.hybR_aeval_ksZ
#print axioms SparseRatInterp.hybR_aeval_ne_zero_of_ks_bind_ne_zero

end

section -- SparseHybGauss


set_option autoImplicit false

namespace SparseRatInterp

open scoped nonZeroDivisors

/-- Joint coprimality is preserved by change of polynomial coordinates. -/
theorem jointCoprime_ringEquiv {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {b : R} {a : ι → R} (h : JointCoprime b a) :
    JointCoprime (e b) (fun j => e (a j)) := by
  intro c hb ha
  have hb' : e.symm c ∣ b := by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm hb
  have ha' (j : ι) : e.symm c ∣ a j := by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm (ha j)
  simpa only [RingEquiv.apply_symm_apply] using (h _ hb' ha').map e

/-- A common divisor over the fraction field descends, up to a nonzero scalar,
to a primitive common divisor over the coefficient ring. -/
theorem jointCoprime_fractionMap {R K ι : Type*} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {b : Polynomial R} {a : ι → Polynomial R} (hb : b ≠ 0) (h : JointCoprime b a) :
    JointCoprime (b.map (algebraMap R K)) (fun j => (a j).map (algebraMap R K)) := by
  classical
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  intro c hcb hca
  have hc : c ≠ 0 := by
    intro hz
    have hbmap : b.map (algebraMap R K) = 0 := zero_dvd_iff.mp (hz ▸ hcb)
    apply hb
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    simpa using hbmap
  let p := IsLocalization.integerNormalization R⁰ c
  obtain ⟨den, hden, hclear⟩ := IsLocalization.integerNormalization_spec R⁰ c
  change p.map (algebraMap R K) = den • c at hclear
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hclear
  have hden0 : algebraMap R K den ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective R K).ne (nonZeroDivisors.ne_zero hden)
  have hunit : IsUnit (Polynomial.C (algebraMap R K den)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hden0)
  have hpc : p.primPart.map (algebraMap R K) ∣ c := by
    apply hunit.dvd_mul_left.mp
    rw [← hclear]
    exact map_dvd (Polynomial.mapRingHom (algebraMap R K)) p.primPart_dvd
  have hlift (f : Polynomial R) (hf : c ∣ f.map (algebraMap R K)) : p.primPart ∣ f :=
    p.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hpc.trans hf)
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hc
    (h _ (hlift b hcb) (fun j => hlift (a j) (hca j)))

/-- Gauss's lemma in the exact univariate coordinates used by Lemma 3.1. -/
theorem jointCoprime_finSucc_fractionMap {F : Type*} [Field F] {ι : Type*} {n : ℕ}
    {b : MvPolynomial (Fin (n + 1)) F} {a : ι → MvPolynomial (Fin (n + 1)) F}
    (hb : b ≠ 0) (h : JointCoprime b a) :
    JointCoprime ((MvPolynomial.finSuccEquiv F n b).map
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
      (fun j => (MvPolynomial.finSuccEquiv F n (a j)).map
        (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))) := by
  have he := jointCoprime_ringEquiv (MvPolynomial.finSuccEquiv F n).toRingEquiv h
  apply jointCoprime_fractionMap _ he
  simpa only [map_zero] using (MvPolynomial.finSuccEquiv F n).toRingEquiv.injective.ne hb

end SparseRatInterp

#print axioms SparseRatInterp.jointCoprime_ringEquiv
#print axioms SparseRatInterp.jointCoprime_fractionMap
#print axioms SparseRatInterp.jointCoprime_finSucc_fractionMap

end

section -- SparseHybUniGauss


set_option autoImplicit false

namespace SparseRatInterp

open MvPolynomial

/-- In a principal ideal ring the given generators span the full ring when
their common divisors are units. This inclusion is preserved by any ring map. -/
private theorem jointCoprime_map_of_principal {R S ι : Type*} [CommRing R] [CommRing S]
    [IsPrincipalIdealRing R] (e : R →+* S) {b : R} {a : ι → R} (h : JointCoprime b a) :
    JointCoprime (e b) (fun j => e (a j)) := by
  let generators : Set R := insert b (Set.range a)
  let I := Ideal.span generators
  obtain ⟨g, hg⟩ := (inferInstance : I.IsPrincipal).principal
  have hd (x : R) (hx : x ∈ generators) : g ∣ x := by
    have hm : x ∈ I := Ideal.subset_span hx
    rw [hg] at hm
    exact Ideal.mem_span_singleton.mp hm
  have htop : I = ⊤ := by
    rw [hg, Ideal.span_singleton_eq_top]
    exact h g (hd b (Set.mem_insert _ _))
      (fun j => hd (a j) (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
  intro c hb ha
  have hle : I ≤ Ideal.comap e (Ideal.span {c}) := by
    apply Ideal.span_le.mpr
    intro x hx
    change e x ∈ Ideal.span {c}
    apply Ideal.mem_span_singleton.mpr
    rcases hx with he | ⟨j, hj⟩
    · simpa only [he] using hb
    · simpa only [← hj] using ha j
  have hone : (1 : R) ∈ I := by simp [htop]
  have hmem : e 1 ∈ Ideal.span {c} := hle hone
  exact isUnit_of_dvd_one (by simpa only [map_one] using Ideal.mem_span_singleton.mp hmem)

set_option maxHeartbeats 600000 in
/-- Gauss descent with the exact coefficient type of `uniIn`. The splitting
first works over the variables different from the distinguished coordinate,
then extends that field to the fraction field of all source variables. -/
theorem jointCoprime_uniIn_fractionMap {F : Type} [Field F] {ι : Type*} {n : ℕ}
    (i : Fin n) {b : MvPolynomial (Fin n) F} {a : ι → MvPolynomial (Fin n) F}
    (hb : b ≠ 0) (h : JointCoprime b a) :
    JointCoprime ((uniIn i b).map
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
      (fun j => (uniIn i (a j)).map
        (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))) := by
  let R := MvPolynomial {k : Fin n // k ≠ i} F
  let S := MvPolynomial (Fin n) F
  let σ : S ≃ₐ[F] Polynomial R :=
    (renameEquiv F (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft F _)
  have hσ (p : S) : σ p = splitAt (F := F) i p := rfl
  have hsplit (p : S) : σ p ≠ 0 ↔ p ≠ 0 := by
    rw [← map_zero σ, σ.injective.ne_iff]
  have hcop : JointCoprime (σ b) (fun j => σ (a j)) :=
    jointCoprime_ringEquiv σ.toRingEquiv h
  have htail : JointCoprime ((σ b).map (algebraMap R (FractionRing R)))
      (fun j => (σ (a j)).map (algebraMap R (FractionRing R))) :=
    jointCoprime_fractionMap ((hsplit b).mpr hb) hcop
  let ρ : R →+* S := (rename (R := F) (Subtype.val : {k : Fin n // k ≠ i} → Fin n)).toRingHom
  have hρ : Function.Injective ρ := rename_injective _ Subtype.val_injective
  let g : R →+* FractionRing S := (algebraMap S (FractionRing S)).comp ρ
  have hg : Function.Injective g := fun _ _ hxy =>
    hρ ((IsFractionRing.injective S (FractionRing S)) hxy)
  let j : FractionRing R →+* FractionRing S := IsFractionRing.lift (g := g) hg
  have hj : j.comp (algebraMap R (FractionRing R)) = g := by
    apply RingHom.ext
    intro x
    change j (algebraMap R (FractionRing R) x) = g x
    exact IsFractionRing.lift_algebraMap (K := FractionRing R) (g := g) hg x
  have hmap := jointCoprime_map_of_principal (Polynomial.mapRingHom j) htail
  change JointCoprime (((σ b).map (algebraMap R (FractionRing R))).map j)
    (fun k => ((σ (a k)).map (algebraMap R (FractionRing R))).map j) at hmap
  simp only [Polynomial.map_map, hj, hσ] at hmap
  simpa only [uniIn_eq_map_splitAt, Polynomial.map_map, ρ, g] using hmap

end SparseRatInterp

#print axioms SparseRatInterp.jointCoprime_uniIn_fractionMap

end

section -- SparseHybExact


set_option autoImplicit false

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

/-- Chuyoon–Shpilka, STOC 2027 submission #569, Lemma 4.1, pp. 12–13.
Diagonal specialization transfers KS nonvanishing to the hybrid map,
and a sparse minor certifies joint coprimality of the revived polynomials.
The rank argument replays Claim 3.2 as proved by martelus trismortuus
(Prove2Me submission e1c3ed99-3d59-4185-acb9-c694407bc3d7). -/
theorem lemma41_checked {F : Type} [Field F] (n s d N q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (_hβ : Function.Injective β)
    (b : MvPolynomial (Fin n) F) (a : Fin N → MvPolynomial (Fin n) F)
    (hb : b ≠ 0) (hbP : InP s d b) (haP : ∀ j, InP s d (a j)) (hgcd : JointCoprime b a) :
    (∀ i : ℕ, i ≤ n → bind₁ (hybH n (paramM n s d) q α β i) b ≠ 0) ∧
    ∀ i : Fin n,
      JointCoprime
        ((MvPolynomial.aeval (hybR n (paramM n s d) q α β i) b).map
          (algebraMap (MvPolynomial (Fin 8) F) (FractionRing (MvPolynomial (Fin 8) F))))
        (fun j => (MvPolynomial.aeval (hybR n (paramM n s d) q α β i) (a j)).map
          (algebraMap (MvPolynomial (Fin 8) F) (FractionRing (MvPolynomial (Fin 8) F)))) := by
  have hbks := hitmap_inP n s d q hq hmq hq2 α β hα b hb hbP
  constructor
  · intro i _
    exact hybH_bind_ne_zero_of_ks_bind_ne_zero n (paramM n s d) q α β i b hbks
  · intro i
    let R := MvPolynomial (Fin n) F
    let T := MvPolynomial (Fin 8) F
    let ρ : R →+* FractionRing T :=
      (algebraMap T (FractionRing T)).comp (bind₁ (hybH n (paramM n s d) q α β i)).toRingHom
    have hrev (p : R) :
        (aeval (hybR n (paramM n s d) q α β i) p).map (algebraMap T (FractionRing T)) =
          (uniIn i p).map ρ := by
      rw [hybR_eq_map_uniIn, Polynomial.map_map]
    let f : Fin (N + 1) → R := Fin.cons b a
    have hf : ∀ j, InP s d (f j) := by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [f, Fin.cons_zero] using hbP
      · simpa only [f, Fin.cons_succ] using haP k
    let δ : ℕ := Finset.univ.sup fun j => (uniIn i (f j)).natDegree
    have hδD : δ ≤ d := by
      apply Finset.sup_le
      intro j _
      exact (uniIn_natDegree i (f j)).trans_le ((hf j).2 i)
    by_cases hδ : δ = 0
    · have hbdeg : (uniIn i b).natDegree ≤ δ := by
        have hh := Finset.le_sup (f := fun j => (uniIn i (f j)).natDegree)
          (Finset.mem_univ (0 : Fin (N + 1)))
        simpa only [f, Fin.cons_zero] using hh
      have hbrev := hybR_aeval_ne_zero_of_ks_bind_ne_zero α β i b hbks
      intro c hcb _
      apply isUnit_of_dvd_unit hcb
      let B := (aeval (hybR n (paramM n s d) q α β i) b).map (algebraMap T (FractionRing T))
      change IsUnit B
      have hB : B ≠ 0 := (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective T (FractionRing T))).mpr hbrev
      have hBdeg : B.natDegree = 0 := by
        change ((aeval (hybR n (paramM n s d) q α β i) b).map
          (algebraMap T (FractionRing T))).natDegree = 0
        rw [hrev]
        exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_map_le.trans (hδ ▸ hbdeg))
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hB, hBdeg, Nat.cast_zero])
    · have hcop := jointCoprime_uniIn_fractionMap i hb hgcd
      have hall : ∀ c : Polynomial (FractionRing R),
          (∀ j, c ∣ (uniIn i (f j)).map (algebraMap R (FractionRing R))) → IsUnit c := by
        intro c hc
        apply hcop c
        · simpa only [f, Fin.cons_zero] using hc (0 : Fin (N + 1))
        · intro j
          simpa only [f, Fin.cons_succ] using hc j.succ
      obtain ⟨Φ, hΦ, hSparse, hDeg, hCert⟩ :=
        uniIn_joint_coprime_certificate n s d (N + 1) i f hf hall δ rfl (by omega)
      have hks := hitmap n s d q hq hmq hq2 α β hα (r := 2 * δ) (by omega)
        Φ hΦ hSparse hDeg
      have hhyb := hybH_bind_ne_zero_of_ks_bind_ne_zero n (paramM n s d) q α β i Φ hks
      have hρ : ρ Φ ≠ 0 := by
        exact fun h => hhyb (IsFractionRing.to_map_eq_zero_iff.mp h)
      intro c hcb hca
      apply hCert (FractionRing T) ρ hρ c
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [f, Fin.cons_zero, ← hrev b] using hcb
      · simpa only [f, Fin.cons_succ, ← hrev (a k)] using hca k

end SparseRatInterp

#print axioms SparseRatInterp.lemma41_checked

end

namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n s d N q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (b : MvPolynomial (Fin n) F) (a : Fin N → MvPolynomial (Fin n) F)
    (hb : b ≠ 0) (hbP : InP s d b) (haP : ∀ j, InP s d (a j)) (hgcd : JointCoprime b a) :
    (∀ i : ℕ, i ≤ n → bind₁ (hybH n (paramM n s d) q α β i) b ≠ 0) ∧
    ∀ i : Fin n,
      JointCoprime
        ((MvPolynomial.aeval (hybR n (paramM n s d) q α β i) b).map
          (algebraMap (MvPolynomial (Fin 8) F) (FractionRing (MvPolynomial (Fin 8) F))))
        (fun j => (MvPolynomial.aeval (hybR n (paramM n s d) q α β i) (a j)).map
          (algebraMap (MvPolynomial (Fin 8) F) (FractionRing (MvPolynomial (Fin 8) F)))) := lemma41_checked n s d N q hq hmq hq2 α β hα hβ b a hb hbP haP hgcd

end SparseRatInterp
