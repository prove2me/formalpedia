-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.central_character_variance
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:49:47.799368+00:00
-- url     : https://prove2.me/submissions/2caf5e4a-470b-46ff-8aec-60c30eb2b944

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace CentralCharacterVariance
attribute [local instance] Classical.propDecidable

private lemma size_eq_sum_rows (L : YoungDiagram) : L.rowLens.sum = L.card := by
  rw [YoungDiagram.rowLens, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, YoungDiagram.card]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (L.colLen 0))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [L.rowLen_eq_card]
    rfl
  · intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (L.up_left_mem le_rfl (Nat.zero_le _) hc))

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

private lemma spechtCharacter_one {d n : ℕ} (Y : Partition d n) :
    spechtCharacter Y 1 = (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : G n) = 1 := by
    apply Matrix.ext
    intro g h
    simp [leftRegular, Matrix.one_apply]
  rw [hL, Matrix.one_mul]
  let K := spechtSpace Y
  let P : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) := K.starProjection.toLinearMap
  have htrace : LinearMap.trace ℂ _ P = (Module.finrank ℂ K : ℂ) := by
    have hP : P = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap := rfl
    rw [hP, LinearMap.trace_comp_comm']
    have hid : K.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
      ext x
      simp
    rw [hid, LinearMap.trace_id]
  rw [← htrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (G n) ℂ)]
  simp [Matrix.trace, spechtProjection, P, K, ket, EuclideanSpace.basisFun_apply]

private lemma partition_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) : Nonempty (Partition d n) := by
  let L := YoungDiagram.ofRowLens [n] ((List.pairwise_singleton (· ≥ ·) n).sortedGE)
  have hmem (i j : ℕ) : (i, j) ∈ L ↔ i = 0 ∧ j < n := by
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨hi, hj⟩
      have h : i = 0 := by simpa using hi
      subst i
      exact ⟨rfl, hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨by simp, hj⟩
  refine ⟨⟨L, ?_, ?_⟩⟩
  · change L.cells.card = n
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.mpr ((hmem c.1 c.2).mp hc).2
    · intro c hc c' hc' h
      exact Prod.ext (((hmem c.1 c.2).mp hc).1.trans ((hmem c'.1 c'.2).mp hc').1.symm) h
    · intro j hj
      exact ⟨(0, j), (hmem 0 j).mpr ⟨rfl, Finset.mem_range.mp hj⟩, rfl⟩
  · by_contra! h
    have hb : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact hd.ne' ((hmem d 0).mp hb).1

private lemma fullCycle_perm (m : Multiset ℕ) (n : ℕ) (hsize : m.sum = n)
    (hpos : ∀ k ∈ m, 0 < k) : ∃ p : G n, fullCycle p = m := by
  let nontriv := m.filter (fun k => 1 < k)
  let triv := m.filter (fun k => ¬ 1 < k)
  have hm : nontriv + triv = m := Multiset.filter_add_not _ _
  have ht : triv = Multiset.replicate triv.card 1 := by
    apply Multiset.eq_replicate_of_mem
    intro k hk
    obtain ⟨hkm, hk1⟩ := Multiset.mem_filter.mp hk
    have := hpos k hkm
    omega
  have hsum : nontriv.sum + triv.card = n := by
    have hts : triv.sum = triv.card := by nth_rw 1 [ht]; simp
    rw [← hts, ← Multiset.sum_add, hm, hsize]
  obtain ⟨p, hp⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n) (m := nontriv)).mpr
    ⟨by rw [Fintype.card_fin]; omega, fun k hk => (Multiset.mem_filter.mp hk).2⟩
  refine ⟨p, ?_⟩
  have hsupp : p.support.card = nontriv.sum := by rw [← Equiv.Perm.sum_cycleType, hp]
  have hc : n - p.support.card = triv.card := by omega
  rw [fullCycle, hp, hc, ← ht, hm]

private lemma uniform_tensor (d n : ℕ) :
    piKron n (Matrix.diagonal fun _ : Fin d => (↑(1 / (d : ℝ)) : ℂ)) =
      ((d : ℂ)^n)⁻¹ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [piKron, one_div]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := Function.ne_iff.mp h
    simp only [piKron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma tp_mul {d n : ℕ} (p q : G n) :
    tensorPermutation d n (p * q) = tensorPermutation d n p * tensorPermutation d n q := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

private lemma fullCycle_via {m n : ℕ} (p : G m) (e : Fin m ↪ Fin n) :
    fullCycle (p.viaEmbedding e) = fullCycle p + Multiset.replicate (n - m) 1 := by
  have ht : (p.viaEmbedding e).cycleType = p.cycleType := by
    unfold Equiv.Perm.viaEmbedding
    exact @Equiv.Perm.cycleType_extendDomain (Fin m) _ _ (Fin n) _ _
      (fun i => i ∈ Set.range e.toFun) (fun _ => Classical.propDecidable _)
      (Equiv.ofInjective e.toFun e.injective) p
  have hs : (p.viaEmbedding e).support.card = p.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ht, Equiv.Perm.sum_cycleType]
  have hn := Fintype.card_le_of_injective e e.injective
  have hp := p.support.card_le_univ
  simp only [Fintype.card_fin] at hn hp
  rw [fullCycle, ht, hs, fullCycle, add_assoc, ← Multiset.replicate_add]
  congr 2
  omega

private def permFor (L : YoungDiagram) : G L.card :=
  (fullCycle_perm (L.rowLens : Multiset ℕ) L.card (size_eq_sum_rows L)
    (fun k hk => L.pos_of_mem_rowLens k hk)).choose

private lemma permFor_spec (L : YoungDiagram) : fullCycle (permFor L) = L.rowLens :=
  (fullCycle_perm (L.rowLens : Multiset ℕ) L.card (size_eq_sum_rows L)
    (fun k hk => L.pos_of_mem_rowLens k hk)).choose_spec

private abbrev Op (r n : ℕ) := Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ

private lemma tp_one (r n : ℕ) : tensorPermutation r n 1 = 1 := by ext; rfl

private lemma tp_adjoint {r n : ℕ} (p : G n) : (tensorPermutation r n p)ᴴ = tensorPermutation r n p⁻¹ := by
  ext x y
  have he : y = x ∘ p.symm ↔ x = y ∘ p := by
    constructor <;> intro h <;> funext i
    · simpa using (congrFun h (p i)).symm
    · simpa using (congrFun h (p.symm i)).symm
  have hp : (p⁻¹ : G n).symm = p := p.symm_symm
  simp only [Matrix.conjTranspose_apply, tensorPermutation, Matrix.of_apply, he, hp]
  split_ifs <;> simp

private def normalizedTrace {r n : ℕ} (A : Op r n) : ℝ := A.trace.re / (r : ℝ)^n

private lemma normalizedTrace_sum {r n : ℕ} {ι : Type*} (S : Finset ι) (A : ι → Op r n) :
    normalizedTrace (∑ i ∈ S, A i) = ∑ i ∈ S, normalizedTrace (A i) := by
  simp [normalizedTrace, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]

private lemma normalizedTrace_one {r n : ℕ} (hr : 0 < r) : normalizedTrace (1 : Op r n) = 1 := by
  simp only [normalizedTrace, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re,
    div_self (by positivity : (r : ℝ)^n ≠ 0)]

private lemma uniform_mass {r n : ℕ} (Y : Partition r n) :
    swSpectrum (unif r) Y = normalizedTrace (isotypicProjector Y) := by
  change (isotypicProjector Y * piKron n (Matrix.diagonal fun _ : Fin r =>
      (↑(1 / (r : ℝ)) : ℂ))).trace.re = normalizedTrace (isotypicProjector Y)
  rw [uniform_tensor, Matrix.mul_smul, mul_one, Matrix.trace_smul]
  simp only [smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, normalizedTrace, div_eq_inv_mul]

private lemma sum_projectors {r n : ℕ} (hr : 0 < r) :
    (∑ Y : Partition r n, isotypicProjector Y) = 1 := by
  obtain ⟨Y⟩ := partition_nonempty hr n
  exact (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.1

private def centralOp (r n : ℕ) (L : YoungDiagram) : Op r n :=
  ∑ e : Fin L.card ↪ Fin n, tensorPermutation r n ((permFor L).viaEmbedding e)

/-- Permutations with the same full cycle type have the same trace on each isotypic space. -/
private lemma projection_trace_class {r n : ℕ} (Y : Partition r n) {a b : G n}
    (h : fullCycle a = fullCycle b) :
    (tensorPermutation r n a * isotypicProjector Y).trace =
      (tensorPermutation r n b * isotypicProjector Y).trace := by
  have ht (p : G n) : (fullCycle p).filter (2 ≤ ·) = p.cycleType := by
    simpa only [Equiv.Perm.parts_partition, fullCycle, Fintype.card_fin] using
      (Equiv.Perm.filter_parts_partition_eq_cycleType (σ := p))
  have hab : a.cycleType = b.cycleType := by rw [← ht a, ← ht b, h]
  obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq hab)
  rw [← hg, tp_mul, tp_mul]
  symm
  rw [Matrix.mul_assoc (tensorPermutation r n g * tensorPermutation r n a),
    ← ((KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.2.2.1 g⁻¹).eq,
    Matrix.mul_assoc (tensorPermutation r n g), Matrix.trace_mul_comm (tensorPermutation r n g),
    Matrix.mul_assoc (tensorPermutation r n a), Matrix.mul_assoc (isotypicProjector Y),
    ← tp_mul, inv_mul_cancel, tp_one, mul_one]

private lemma trace_central {r n : ℕ} (L : YoungDiagram) (Y : Partition r n) :
    (centralOp r n L * isotypicProjector Y).trace.re =
      (isotypicProjector Y).trace.re * sharp L Y.val := by
  obtain ⟨M, hM, hdM⟩ := Y
  subst n
  let Y : Partition r M.card := ⟨M, rfl, hdM⟩
  change (centralOp r M.card L * isotypicProjector Y).trace.re =
    (isotypicProjector Y).trace.re * sharp L M
  let S := (Finset.univ : Finset (G M.card)).filter (fun p =>
    fullCycle p = (L.rowLens : Multiset ℕ) + Multiset.replicate (M.card - L.card) 1)
  have hrows : (L.rowLens : Multiset ℕ).sum = L.card := size_eq_sum_rows L
  by_cases hsize : L.card ≤ M.card
  · let dS : ℝ := Module.finrank ℂ (schurModule Y)
    have hformula (p : G M.card) : (tensorPermutation r M.card p * isotypicProjector Y).trace.re =
        dS * character M p := by
      rw [(KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.2.2.2 p,
        ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      rfl
    have htr : (isotypicProjector Y).trace.re = dS * (dim M : ℝ) := by
      have ht := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.2.2.2 (1 : G M.card)
      rw [tp_one, one_mul, spechtCharacter_one] at ht
      rw [ht, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.ofReal_re]
      rfl
    have hdim : (dim M : ℝ) ≠ 0 := by
      intro h
      have h0 : Module.finrank ℂ (spechtSpace Y) = 0 := by exact_mod_cast h
      exact (KWSpectrum.Estimator.eq_2_4_projections Y).1 (by simp [isotypicProjector, h0])
    have he (e : Fin L.card ↪ Fin M.card) : (permFor L).viaEmbedding e ∈ S := by
      simp [S, fullCycle_via, permFor_spec]
    have hterm (e : Fin L.card ↪ Fin M.card) :
        (tensorPermutation r M.card ((permFor L).viaEmbedding e) * isotypicProjector Y).trace.re =
          dS * ((∑ p ∈ S, character M p) / S.card) := by
      have hcard : (S.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨_, he e⟩).ne'
      rw [← mul_div_assoc, Finset.mul_sum]
      refine (Finset.sum_congr rfl (fun p hp => ?_) |> congrArg (fun x : ℝ => x / S.card) |>.trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard])).symm
      rw [← hformula, projection_trace_class Y ((Finset.mem_filter.mp hp).2.trans
        (Finset.mem_filter.mp (he e)).2.symm)]
    simp only [centralOp, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, hterm,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin,
      sharp, sharpParts, hrows, if_pos hsize, htr]
    change _ = dS * (dim M : ℝ) * (falling M.card L.card * ((∑ p ∈ S, character M p) / S.card) / dim M)
    unfold falling
    field_simp
  · rw [sharp, sharpParts, hrows, if_neg hsize, mul_zero]
    unfold centralOp
    let : IsEmpty (Fin L.card ↪ Fin M.card) := Fintype.card_eq_zero_iff.mp
      (by simp [Fintype.card_embedding_eq, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hsize)])
    simp

private lemma moment_eq_trace {r n : ℕ} (hr : 0 < r) (L : YoungDiagram) :
    expect (n := n) (unif r) (sharp L) = normalizedTrace (centralOp r n L) := by
  unfold expect
  simp only [uniform_mass]
  have he (Y : Partition r n) : normalizedTrace (isotypicProjector Y) * sharp L Y.val =
      normalizedTrace (centralOp r n L * isotypicProjector Y) := by
    rw [normalizedTrace, normalizedTrace, trace_central, div_mul_eq_mul_div]
  simp_rw [he]
  rw [← normalizedTrace_sum, ← Matrix.mul_sum, sum_projectors hr, mul_one]

private lemma mass_sum {r n : ℕ} (hr : 0 < r) : (∑ Y : Partition r n, swSpectrum (unif r) Y) = 1 := by
  simp_rw [uniform_mass]
  rw [← normalizedTrace_sum, sum_projectors hr, normalizedTrace_one hr]

private lemma variance_expand {r n : ℕ} (hr : 0 < r) (F : YoungDiagram → ℝ) :
    schurVariance (n := n) (unif r) F =
      expect (n := n) (unif r) (fun L => F L ^ 2) - expect (n := n) (unif r) F ^ 2 := by
  let c := expect (n := n) (unif r) F
  change (∑ Y : Partition r n, swSpectrum (unif r) Y * (F Y.val - c)^2) = _
  have hex (w x : ℝ) : w * (x - c)^2 = w * x^2 - 2*c*(w*x) + w*c^2 := by ring
  simp_rw [hex,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mass_sum hr]
  change expect (n := n) (unif r) (fun L => F L^2) - 2*c*c + 1*c^2 =
    expect (n := n) (unif r) (fun L => F L^2) - c^2
  ring

private lemma second_moment_le_trace {r n : ℕ} (hr : 0 < r) (L : YoungDiagram) :
    expect (n := n) (unif r) (fun M => sharp L M ^ 2) ≤
      normalizedTrace (centralOp r n L * (centralOp r n L)ᴴ) := by
  let A := centralOp r n L
  unfold expect
  simp only [uniform_mass]
  have hY (Y : Partition r n) : normalizedTrace (isotypicProjector Y) * sharp L Y.val ^ 2 ≤
      normalizedTrace (A * isotypicProjector Y * Aᴴ) := by
    let P := isotypicProjector Y
    let x := sharp L Y.val
    let B : Op r n := A - (x : ℂ) • (1 : Op r n)
    have hP := KWSpectrum.Estimator.eq_2_4_projections Y
    have hpos : 0 ≤ (B * P * Bᴴ).trace.re := by
      have he : (B * P) * (B * P)ᴴ = B * P * Bᴴ := by
        rw [Matrix.conjTranspose_mul, hP.2.1, ← Matrix.mul_assoc, Matrix.mul_assoc B, hP.2.2.1]
      rw [← he]
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_self_mul_conjTranspose (B * P)).diag_nonneg (i := i))).1
    have h1 : (A * P).trace.re = P.trace.re * x := trace_central L Y
    have h2 : (P * Aᴴ).trace.re = P.trace.re * x := by
      have hh := congrArg Complex.re (Matrix.trace_conjTranspose (A * P))
      simp only [Matrix.conjTranspose_mul, show Pᴴ = P from hP.2.1, Complex.star_def, Complex.conj_re] at hh
      exact hh.trans h1
    have hB : B * P * Bᴴ = A * P * Aᴴ - (x : ℂ) • (P * Aᴴ) - (x : ℂ) • (A * P) +
        (x : ℂ)^2 • P := by
      simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, pow_two]
      abel
    rw [hB] at hpos
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.sub_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, h1, h2] at hpos
    change P.trace.re / (r : ℝ)^n * x^2 ≤ (A * P * Aᴴ).trace.re / (r : ℝ)^n
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine (Finset.sum_le_sum fun Y _ => hY Y).trans_eq ?_
  rw [← normalizedTrace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_projectors hr, mul_one]

open Equiv.Perm in
private def cycleIndex {n : ℕ} (p : G n) (i : Fin n) :
    p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
  if hi : i ∈ p.support then
    Sum.inl ⟨p.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
  else Sum.inr ⟨i, notMem_support.mp hi⟩

open Equiv.Perm in
private lemma cycleIndex_eq {n : ℕ} (p : G n) (i j : Fin n) :
    cycleIndex p i = cycleIndex p j ↔ p.SameCycle i j := by
  by_cases hi : i ∈ p.support <;> by_cases hj : j ∈ p.support
  · simp only [cycleIndex, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact (sameCycle_iff_cycleOf_eq_of_mem_support hi hj).symm
  · simp only [cycleIndex, dif_pos hi, dif_neg hj, reduceCtorEq, false_iff]
    exact fun h => hj (h.mem_support_iff.mp hi)
  · simp only [cycleIndex, dif_pos hj, dif_neg hi, reduceCtorEq, false_iff]
    exact fun h => hi (h.mem_support_iff.mpr hj)
  · simp only [cycleIndex, dif_neg hi, dif_neg hj, Sum.inr.injEq, Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (notMem_support.mp hi)⟩

private noncomputable def cycleRepresentative {n : ℕ} (p : G n) :
    (p.cycleFactorsFinset ⊕ Function.fixedPoints p) → Fin n := by
  intro c
  rcases c with (⟨w, hw⟩ | ⟨i, _⟩)
  · exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose
  · exact i

private lemma cycleRepresentative_spec {n : ℕ} (p : G n)
    (c : p.cycleFactorsFinset ⊕ Function.fixedPoints p) : cycleIndex p (cycleRepresentative p c) = c := by
  rcases c with (⟨w, hw⟩ | ⟨i, hi⟩)
  · let j := cycleRepresentative p (Sum.inl ⟨w, hw⟩)
    have hm : w j ≠ j := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose_spec.1
    have h := Equiv.Perm.cycle_is_cycleOf (Equiv.Perm.mem_support.mpr hm) hw
    have hj : j ∈ p.support := Equiv.Perm.support_cycleOf_le p j (h ▸ Equiv.Perm.mem_support.mpr hm)
    change cycleIndex p j = Sum.inl ⟨w, hw⟩
    simp only [cycleIndex, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact h.symm
  · have hn : i ∉ p.support := Equiv.Perm.notMem_support.mpr hi
    simp [cycleRepresentative, cycleIndex, hn]

private abbrev Cycle {m : ℕ} (p : G m) := p.cycleFactorsFinset ⊕ Function.fixedPoints p

private lemma card_cycles {m : ℕ} (p : G m) : Fintype.card (Cycle p) = (fullCycle p).card := by
  rw [Fintype.card_sum, Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType]
  simp [fullCycle, Equiv.Perm.cycleType_def]

private abbrev FixedWords (r : ℕ) {n : ℕ} (p : G n) :=
  {x : Fin n → Fin r // x ∘ p = x}

private lemma trace_perm_words {r n : ℕ} (p : G n) :
    (tensorPermutation r n p).trace.re = Fintype.card (FixedWords r p) := by
  have he (x : Fin n → Fin r) : x = x ∘ p.symm ↔ x ∘ p = x := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (p i)
    · simpa using congrFun h (p.symm i)
  simp only [Matrix.trace, Matrix.diag_apply, tensorPermutation, Matrix.of_apply, he,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.ofReal_natCast,
    Complex.ofReal_re, Fintype.card_subtype]

private lemma card_fixedWords {r n : ℕ} (p : G n) :
    Fintype.card (FixedWords r p) = r ^ (fullCycle p).card := by
  let f : FixedWords r p ≃ (Cycle p → Fin r) := by
    refine ⟨fun x c => x.val (cycleRepresentative p c), fun g => ⟨fun i => g (cycleIndex p i), ?_⟩, ?_, ?_⟩
    · funext i
      exact congrArg g ((cycleIndex_eq p _ _).mpr ((Equiv.Perm.SameCycle.refl p i).apply_left))
    · intro x
      apply Subtype.ext
      funext i
      have hi := (cycleIndex_eq p _ _).mp (cycleRepresentative_spec p (cycleIndex p i))
      obtain ⟨j, _, _, hj⟩ := Equiv.Perm.SameCycle.exists_pow_eq p hi
      have hpow (k : ℕ) : x.val ((p ^ k) (cycleRepresentative p (cycleIndex p i))) =
          x.val (cycleRepresentative p (cycleIndex p i)) := by
        induction k with
        | zero => simp
        | succ k hk =>
          rw [pow_succ', Equiv.Perm.mul_apply, ← Function.comp_apply (f := x.val), x.property, hk]
      exact (hpow j).symm.trans (congrArg x.val hj)
    · intro g
      funext c
      exact congrArg g (cycleRepresentative_spec p c)
  rw [Fintype.card_congr f, Fintype.card_fun, Fintype.card_fin, card_cycles]

private def positions {m : ℕ} {β : Type} (e : Fin m ↪ β) : Finset β := Finset.univ.map e

@[simp] private lemma mem_positions {m : ℕ} {β : Type} (e : Fin m ↪ β) (x : β) :
    x ∈ positions e ↔ x ∈ Set.range e := by simp [positions]

@[simp] private lemma card_positions {m : ℕ} {β : Type} (e : Fin m ↪ β) :
    (positions e).card = m := by simp [positions]

private abbrev Missed {m n : ℕ} (p : G m) (e : Fin m ↪ Fin n) (S : Finset (Fin n)) :=
  {c : Cycle p // ∀ i, cycleIndex p i = c → e i ∉ S}

private lemma card_missed {m n : ℕ} (p : G m) (e : Fin m ↪ Fin n) (S : Finset (Fin n)) :
    Fintype.card (Missed p e S) ≤ (fullCycle p).card - (if (S ∩ positions e).Nonempty then 1 else 0) := by
  split_ifs with hs
  · obtain ⟨x, hxS, hxe⟩ := hs.imp (fun _ h => Finset.mem_inter.mp h)
    obtain ⟨i, rfl⟩ := (mem_positions e x).mp hxe
    have hlt := Fintype.card_subtype_lt (p := fun c : Cycle p => ∀ j, cycleIndex p j = c → e j ∉ S)
      (x := cycleIndex p i) (fun h => h i rfl hxS)
    change Fintype.card (Missed p e S) < Fintype.card (Cycle p) at hlt
    rw [card_cycles] at hlt
    omega
  · rw [Nat.sub_zero, ← card_cycles]
    exact Fintype.card_subtype_le _

/-- A word along a row is determined by its values at shared positions and at
one representative of each cycle that misses the shared positions. -/
private lemma row_agreement {m n : ℕ} {β : Type} (p : G m) (e : Fin m ↪ Fin n)
    (S : Finset (Fin n)) (x y : Fin n → β)
    (hstep : ∀ i, e i ∉ S → x (e (p i)) = x (e i) ∧ y (e (p i)) = y (e i))
    (hshared : ∀ j ∈ S, x j = y j)
    (hmiss : ∀ c : Missed p e S, x (e (cycleRepresentative p c.val)) = y (e (cycleRepresentative p c.val)))
    (i : Fin m) : x (e i) = y (e i) := by
  by_contra hne
  have hpow (k : ℕ) : x (e ((p^k) i)) ≠ y (e ((p^k) i)) := by
    induction k with
    | zero => simpa using hne
    | succ k hk =>
      have hj : e ((p^k) i) ∉ S := fun h => hk (hshared _ h)
      rw [pow_succ', Equiv.Perm.mul_apply, (hstep _ hj).1, (hstep _ hj).2]
      exact hk
  have hcycle (j : Fin m) (h : cycleIndex p j = cycleIndex p i) : x (e j) ≠ y (e j) := by
    obtain ⟨k, _, _, hk⟩ := Equiv.Perm.SameCycle.exists_pow_eq p ((cycleIndex_eq p j i).mp h).symm
    simpa only [hk] using hpow k
  let c : Missed p e S := ⟨cycleIndex p i, fun j hj hjs => hcycle j hj (hshared _ hjs)⟩
  exact hcycle (cycleRepresentative p c.val) (cycleRepresentative_spec p c.val) (hmiss c)

/-- Count fixed words of a product of two copies of the permutation. The
cover counts all positions labelled by at least one row, including fixed points. -/
private lemma card_joint_words {r m n : ℕ} (hr : 0 < r) (p : G m) (e f : Fin m ↪ Fin n) :
    let U := positions e ∪ positions f
    let S := positions e ∩ positions f
    let δ := if S.Nonempty then 1 else 0
    Fintype.card (FixedWords r ((p.viaEmbedding e) * (p.viaEmbedding f)⁻¹)) ≤
      r ^ ((n - U.card) + S.card + 2 * ((fullCycle p).card - δ)) := by
  classical
  intro U S δ
  let O := (Finset.univ : Finset (Fin n)) \ U
  let I := O ⊕ S ⊕ Missed p e S ⊕ Missed p f S
  let take : FixedWords r ((p.viaEmbedding e) * (p.viaEmbedding f)⁻¹) → (I → Fin r) :=
    fun x i => match i with
      | .inl j => x.val j.val
      | .inr (.inl j) => x.val j.val
      | .inr (.inr (.inl c)) => x.val (e (cycleRepresentative p c.val))
      | .inr (.inr (.inr c)) => x.val (f (cycleRepresentative p c.val))
  have hval (x : FixedWords r ((p.viaEmbedding e) * (p.viaEmbedding f)⁻¹)) (i : Fin n) :
      x.val ((p.viaEmbedding e) i) = x.val ((p.viaEmbedding f) i) := by
    have hi := congrFun x.property ((p.viaEmbedding f) i)
    simpa only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hi
  have hinj : Function.Injective take := by
    intro x y hxy
    apply Subtype.ext
    funext j
    have hs (i : Fin n) (hi : i ∈ S) : x.val i = y.val i := congrFun hxy (.inr (.inl ⟨i, hi⟩))
    by_cases he : j ∈ positions e
    · obtain ⟨i, rfl⟩ := (mem_positions e j).mp he
      apply row_agreement p e S x.val y.val _ hs (fun c => congrFun hxy (.inr (.inr (.inl c)))) i
      intro i hi
      have hnot : e i ∉ Set.range f := by
        intro hh
        exact hi (Finset.mem_inter.mpr ⟨(mem_positions e _).mpr ⟨i,rfl⟩, (mem_positions f _).mpr hh⟩)
      constructor
      · simpa only [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot]
          using hval x (e i)
      · simpa only [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot]
          using hval y (e i)
    · by_cases hf : j ∈ positions f
      · obtain ⟨i, rfl⟩ := (mem_positions f j).mp hf
        apply row_agreement p f S x.val y.val _ hs (fun c => congrFun hxy (.inr (.inr (.inr c)))) i
        intro i hi
        have hnot : f i ∉ Set.range e := by
          intro hh
          exact hi (Finset.mem_inter.mpr ⟨(mem_positions e _).mpr hh, (mem_positions f _).mpr ⟨i,rfl⟩⟩)
        constructor
        · simpa only [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot]
            using (hval x (f i)).symm
        · simpa only [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot]
            using (hval y (f i)).symm
      · exact congrFun hxy (.inl ⟨j, by simp [O, U, he, hf]⟩)
  refine (Fintype.card_le_of_injective take hinj).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_right hr
  have hO : Fintype.card O = n - U.card := by simp [O]
  have heS : S ∩ positions e = S := Finset.inter_eq_left.mpr (Finset.inter_subset_left)
  have hfS : S ∩ positions f = S := Finset.inter_eq_left.mpr (Finset.inter_subset_right)
  have he := card_missed p e S
  have hf := card_missed p f S
  rw [heS] at he
  rw [hfS] at hf
  simp only [I, Fintype.card_sum, hO, Fintype.card_coe]
  dsimp [δ]
  omega

/-- Each equality pattern of two injections is a quotient of their disjoint
label sets, with injective restrictions to both rows. -/
private abbrev PairPattern (m : ℕ) :=
  {s : Setoid (Fin m ⊕ Fin m) //
    Function.Injective (fun i => Quotient.mk s (.inl i)) ∧
    Function.Injective (fun i => Quotient.mk s (.inr i))}

private def patternRel {m : ℕ} (s : PairPattern m) : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Bool :=
  fun x y => decide (s.val.r x y)

private lemma patternRel_inj {m : ℕ} : Function.Injective (patternRel (m := m)) := by
  intro s t h
  apply Subtype.ext
  ext x y
  have hh := congrFun (congrFun h x) y
  simpa only [patternRel, decide_eq_decide] using hh

private instance {m : ℕ} : Finite (PairPattern m) := Finite.of_injective _ patternRel_inj

private noncomputable instance {m : ℕ} : Fintype (PairPattern m) := Fintype.ofFinite _

private noncomputable instance {α : Type} [Finite α] (s : Setoid α) : Fintype (Quotient s) :=
  Fintype.ofFinite _

private lemma card_patterns (m : ℕ) : Fintype.card (PairPattern m) ≤ 2 ^ ((m + m)^2) := by
  have h := Fintype.card_le_of_injective _ (patternRel_inj (m := m))
  simpa [Fintype.card_fun, pow_mul, pow_two] using h

private def leftRow {m : ℕ} (s : PairPattern m) : Fin m ↪ Quotient s.val :=
  ⟨fun i => Quotient.mk _ (.inl i), s.property.1⟩

private def rightRow {m : ℕ} (s : PairPattern m) : Fin m ↪ Quotient s.val :=
  ⟨fun i => Quotient.mk _ (.inr i), s.property.2⟩

private def patternOf {m : ℕ} {β : Type} (e f : Fin m ↪ β) : PairPattern m :=
  ⟨Setoid.ker (Sum.elim e f), fun _ _ h => e.injective (Quotient.exact h),
      fun _ _ h => f.injective (Quotient.exact h)⟩

private def assemble {m : ℕ} {β : Type} (s : PairPattern m) (g : Quotient s.val ↪ β) :
    (Fin m ↪ β) × (Fin m ↪ β) := ((leftRow s).trans g, (rightRow s).trans g)

private lemma pattern_assemble {m : ℕ} {β : Type} (s : PairPattern m) (g : Quotient s.val ↪ β) :
    patternOf (assemble s g).1 (assemble s g).2 = s := by
  apply Subtype.ext
  ext x y
  have hx (z : Fin m ⊕ Fin m) : Sum.elim (assemble s g).1 (assemble s g).2 z = g (Quotient.mk _ z) :=
    by cases z <;> rfl
  change Sum.elim _ _ x = Sum.elim _ _ y ↔ s.val.r x y
  rw [hx, hx]
  exact ⟨fun h => Quotient.exact (g.injective h), fun h => congrArg g (Quotient.sound h)⟩

private def assembleEquiv (m : ℕ) (β : Type) :
    (Σ s : PairPattern m, Quotient s.val ↪ β) ≃ ((Fin m ↪ β) × (Fin m ↪ β)) := by
  refine Equiv.ofBijective (fun x => assemble x.1 x.2) ⟨?_, ?_⟩
  · intro ⟨s, g⟩ ⟨t, h⟩ he
    change assemble s g = assemble t h at he
    have hst : s = t := by rw [← pattern_assemble s g, ← pattern_assemble t h, he]
    subst t
    congr 1
    ext z
    refine Quotient.inductionOn z ?_
    intro x
    cases x with
    | inl i => exact congrArg (fun q : (Fin m ↪ β) × (Fin m ↪ β) => q.1 i) he
    | inr i => exact congrArg (fun q : (Fin m ↪ β) × (Fin m ↪ β) => q.2 i) he
  · intro ⟨e, f⟩
    let v : Fin m ⊕ Fin m → β := Sum.elim e f
    exact ⟨⟨patternOf e f, ⟨Setoid.kerLift v, Setoid.kerLift_injective v⟩⟩, rfl⟩

private lemma row_cover {m : ℕ} (s : PairPattern m) :
    positions (leftRow s) ∪ positions (rightRow s) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  cases x with
  | inl i => exact Finset.mem_union_left _ ((mem_positions _ _).mpr ⟨i, rfl⟩)
  | inr i => exact Finset.mem_union_right _ ((mem_positions _ _).mpr ⟨i, rfl⟩)

private lemma card_assembled_cover {m n : ℕ} (s : PairPattern m) (g : Quotient s.val ↪ Fin n) :
    (positions (assemble s g).1 ∪ positions (assemble s g).2).card = Fintype.card (Quotient s.val) := by
  change ((Finset.univ.map ((leftRow s).trans g)) ∪
    (Finset.univ.map ((rightRow s).trans g))).card = _
  rw [← Finset.map_map, ← Finset.map_map, ← Finset.map_union]
  change ((positions (leftRow s) ∪ positions (rightRow s)).map g).card = _
  rw [row_cover, Finset.card_map, Finset.card_univ]

private lemma normalizedTrace_smul {r n : ℕ} (x : ℝ) (A : Op r n) :
    normalizedTrace ((x : ℂ) • A) = x * normalizedTrace A := by
  simp only [normalizedTrace, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

private lemma variance_le_trace {r n : ℕ} (hr : 0 < r) (L : YoungDiagram) :
    schurVariance (n := n) (unif r) (sharp L) ≤
      normalizedTrace (centralOp r n L * (centralOp r n L)ᴴ) -
        normalizedTrace (centralOp r n L)^2 := by
  rw [variance_expand hr, moment_eq_trace hr]
  exact sub_le_sub_right (second_moment_le_trace hr L) _

private lemma variance_small_card {r n : ℕ} (hr : 0 < r) (L : YoungDiagram) (h : L.card ≤ 1) :
    schurVariance (n := n) (unif r) (sharp L) ≤ 0 := by
  let a := falling n L.card
  have hp : permFor L = 1 := Equiv.ext fun i => Fin.ext (by have := i.isLt; omega)
  have hA : centralOp r n L = (a : ℂ) • (1 : Op r n) := by
    have he (e : Fin L.card ↪ Fin n) : (1 : G L.card).viaEmbedding e = 1 :=
      (Equiv.Perm.viaEmbeddingHom e).map_one
    simp only [centralOp, hp, he, tp_one, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul ℂ, a, falling, Complex.ofReal_natCast]
  refine (variance_le_trace hr L).trans ?_
  rw [hA, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, mul_one, normalizedTrace_smul, normalizedTrace_smul,
    normalizedTrace_one hr]
  ring_nf
  rfl

private def singleTrace (r n : ℕ) (L : YoungDiagram) : ℝ :=
  (r : ℝ) ^ (L.colLen 0 + (n - L.card)) / (r : ℝ)^n

private lemma single_trace {r n : ℕ} (L : YoungDiagram) (e : Fin L.card ↪ Fin n) :
    normalizedTrace (tensorPermutation r n ((permFor L).viaEmbedding e)) = singleTrace r n L := by
  simp [normalizedTrace, trace_perm_words, card_fixedWords, fullCycle_via, permFor_spec, singleTrace]

private def jointTrace {m n : ℕ} (r : ℕ) (p : G m) (e f : Fin m ↪ Fin n) : ℝ :=
  normalizedTrace (tensorPermutation r n ((p.viaEmbedding e) * (p.viaEmbedding f)⁻¹))

private lemma centered_trace_sum {r n : ℕ} (L : YoungDiagram) :
    normalizedTrace (centralOp r n L * (centralOp r n L)ᴴ) -
        normalizedTrace (centralOp r n L)^2 =
      ∑ ef : (Fin L.card ↪ Fin n) × (Fin L.card ↪ Fin n),
        (jointTrace r (permFor L) ef.1 ef.2 - singleTrace r n L ^ 2) := by
  have hs : normalizedTrace (centralOp r n L)^2 = ∑ _ : Fin L.card ↪ Fin n,
      ∑ _ : Fin L.card ↪ Fin n, singleTrace r n L ^ 2 := by
    rw [centralOp, normalizedTrace_sum, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum, single_trace, ← pow_two]
  rw [hs, Fintype.sum_prod_type]
  simp only [centralOp, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    normalizedTrace_sum, tp_adjoint, ← tp_mul, jointTrace, Finset.sum_sub_distrib]
  exact congrArg (fun x : ℝ => x - _) Finset.sum_comm

private lemma cover_sizes {m n : ℕ} (e f : Fin m ↪ Fin n) :
    (positions e ∪ positions f).card + (positions e ∩ positions f).card = m + m := by
  rw [Finset.card_union_add_card_inter, card_positions, card_positions]

private lemma colLen_pos (L : YoungDiagram) (h : 0 < L.card) : 0 < L.colLen 0 := by
  rw [← show (fullCycle (permFor L)).card = L.colLen 0 by simp [permFor_spec], ← card_cycles]
  exact Fintype.card_pos_iff.mpr ⟨cycleIndex (permFor L) ⟨0, h⟩⟩

private lemma joint_bound {r n : ℕ} (hr : 0 < r) (L : YoungDiagram)
    (e f : Fin L.card ↪ Fin n) :
    let t := (positions e ∪ positions f).card
    jointTrace r (permFor L) e f - (singleTrace r n L)^2 ≤
      (r : ℝ) ^ (L.card + L.card - t + 2 * (L.colLen 0 - 1)) / (r : ℝ)^t := by
  dsimp only
  let t := (positions e ∪ positions f).card
  let s := (positions e ∩ positions f).card
  let R : ℝ := r
  have hR : 0 < R := by
    change 0 < (r : ℝ)
    exact_mod_cast hr
  have htn : t ≤ n := by simpa [t] using Finset.card_le_univ (positions e ∪ positions f)
  have hts : t + s = L.card + L.card := cover_sizes e f
  have hcount := card_joint_words hr (permFor L) e f
  change Fintype.card (FixedWords r _) ≤ r ^ ((n - t) + s +
    2 * ((fullCycle (permFor L)).card - (if (positions e ∩ positions f).Nonempty then 1 else 0))) at hcount
  rw [permFor_spec, Multiset.coe_card, YoungDiagram.length_rowLens] at hcount
  by_cases h : (positions e ∩ positions f).Nonempty
  · rw [if_pos h] at hcount
    have hs : L.card + L.card - t = s := by omega
    change jointTrace r (permFor L) e f - (singleTrace r n L)^2 ≤
      R ^ (L.card + L.card - t + 2 * (L.colLen 0 - 1)) / R^t
    rw [hs]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    rw [jointTrace, normalizedTrace, trace_perm_words]
    have hc : (Fintype.card (FixedWords r (((permFor L).viaEmbedding e) * ((permFor L).viaEmbedding f)⁻¹)) : ℝ) ≤
        R ^ ((n - t) + s + 2 * (L.colLen 0 - 1)) := by
      dsimp only [R]
      exact_mod_cast hcount
    refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ R^n)).trans_eq ?_
    have hp : R^n = R^(n-t) * R^t := by rw [← pow_add, Nat.sub_add_cancel htn]
    rw [add_assoc, pow_add, hp]
    field_simp
  · rw [if_neg h, Nat.sub_zero] at hcount
    have hs : s = 0 := by simp [s, Finset.not_nonempty_iff_eq_empty.mp h]
    rw [hs, add_zero] at hcount
    refine le_trans (sub_nonpos.mpr ?_) (by positivity)
    rw [jointTrace, normalizedTrace, trace_perm_words]
    have hc : (Fintype.card (FixedWords r (((permFor L).viaEmbedding e) * ((permFor L).viaEmbedding f)⁻¹)) : ℝ) ≤
        R ^ ((n - t) + 2 * L.colLen 0) := by
      dsimp only [R]
      exact_mod_cast hcount
    refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ R^n)).trans_eq ?_
    change R^(n - t + 2 * L.colLen 0) / R^n = (R^(L.colLen 0 + (n - L.card)) / R^n)^2
    rw [div_pow, ← pow_mul, ← pow_mul]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add, ← pow_add]
    congr 1
    omega

/-- Summing all choices of labels for a pattern costs at most `n^t`.
Using `n = r^2/ω^2` and `t + s = 2|μ|` converts its contribution to the target scale. -/
private lemma one_pattern_bound {r n : ℕ} {ω : ℝ} (h : RankRegime r n ω)
    (L : YoungDiagram) (hL : 2 ≤ L.card) (s : PairPattern L.card) :
    (∑ e : Quotient s.val ↪ Fin n,
      (jointTrace r (permFor L) (assemble s e).1 (assemble s e).2 - singleTrace r n L ^ 2)) ≤
      (r : ℝ)^(2*observableWeight L-2)/ω^4 := by
  obtain ⟨hr, _, hω, _, hn⟩ := h
  let t := Fintype.card (Quotient s.val)
  let R : ℝ := r
  have hR : 0 < R := by
    change 0 < (r : ℝ)
    exact_mod_cast hr
  have hw : 0 < ω := by linarith
  have hc := Finset.card_union_add_card_inter (positions (leftRow s)) (positions (rightRow s))
  rw [row_cover, Finset.card_univ, card_positions, card_positions] at hc
  have hmt : L.card ≤ t := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (leftRow s)
  have hlen := colLen_pos L (by omega)
  let b := R ^ (L.card + L.card - t + 2 * (L.colLen 0 - 1)) / R^t
  calc
    _ ≤ ∑ _ : Quotient s.val ↪ Fin n, b := by
      apply Finset.sum_le_sum
      intro e _
      have he := joint_bound hr L (assemble s e).1 (assemble s e).2
      simpa only [card_assembled_cover] using he
    _ = (n.descFactorial t : ℝ) * b := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_fin, t]
    _ ≤ (n : ℝ)^t * b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n t)
      (by dsimp only [b]; positivity)
    _ = R^(2*observableWeight L-2)/ω^(2*t) := by
      have hratio : (n : ℝ) / R = R / ω^2 := by rw [hn]; dsimp [R]; field_simp
      have hpow : t + (L.card + L.card - t + 2 * (L.colLen 0 - 1)) = 2 * observableWeight L - 2 := by
        unfold observableWeight
        change t + (positions (leftRow s) ∩ positions (rightRow s)).card = L.card + L.card at hc
        omega
      dsimp only [b]
      calc
        _ = ((n : ℝ) / R)^t * R ^ (L.card + L.card - t + 2 * (L.colLen 0 - 1)) := by rw [div_pow]; ring
        _ = _ := by rw [hratio, div_pow, ← pow_mul, div_mul_eq_mul_div, ← pow_add, hpow]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by linarith : 1 ≤ ω) (by omega)

private lemma patterns_le_exp (L : YoungDiagram) (hk : 2 ≤ observableWeight L) :
    (Fintype.card (PairPattern L.card) : ℝ) ≤
      Real.exp (4 * (observableWeight L : ℝ)^2 * Real.log (observableWeight L)) := by
  have hm : (L.card : ℝ) ≤ (observableWeight L : ℝ) := by
    exact_mod_cast Nat.le_add_right L.card (L.colLen 0)
  have hk' : (2 : ℝ) ≤ observableWeight L := by exact_mod_cast hk
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk'
  have hsq : (((L.card + L.card : ℕ)^2 : ℕ) : ℝ) ≤ 4 * (observableWeight L : ℝ)^2 := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg (Nat.cast_nonneg L.card) (Nat.cast_nonneg (observableWeight L)))]
  calc
    _ ≤ (2 : ℝ)^((L.card + L.card)^2) := by exact_mod_cast card_patterns L.card
    _ = Real.exp ((((L.card + L.card)^2 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul hsq hl (Real.log_nonneg (by norm_num)) (by positivity))

end CentralCharacterVariance

open CentralCharacterVariance in
/-- The uniform Schur-law variance of a central character. -/
theorem solution : ∃ b : ℝ, 0 < b ∧ ∀ mu : YoungDiagram, 2 ≤ observableWeight mu →
      ∀ r n : ℕ, ∀ omega : ℝ, RankRegime r n omega →
        schurVariance (n := n) (unif r) (sharp mu) ≤
          Real.exp (b*(observableWeight mu : ℝ)^2*Real.log (observableWeight mu)) *
            (r : ℝ)^(2*observableWeight mu-2)/omega^4 := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro L hL r n ω h
  by_cases hs : L.card ≤ 1
  · exact (variance_small_card h.1 L hs).trans (by positivity)
  refine (variance_le_trace h.1 L).trans ?_
  rw [centered_trace_sum]
  rw [← Equiv.sum_comp (assembleEquiv L.card (Fin n)), Fintype.sum_sigma]
  change (∑ s : PairPattern L.card, ∑ e : Quotient s.val ↪ Fin n,
    (jointTrace r (permFor L) (assemble s e).1 (assemble s e).2 - singleTrace r n L ^ 2)) ≤ _
  calc
    _ ≤ ∑ _ : PairPattern L.card, (r : ℝ)^(2*observableWeight L-2)/ω^4 :=
      Finset.sum_le_sum (fun s _ => one_pattern_bound h L (by omega) s)
    _ = (Fintype.card (PairPattern L.card) : ℝ) * ((r : ℝ)^(2*observableWeight L-2)/ω^4) := by simp
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (patterns_le_exp L hL) (by positivity)
