-- Prove2me | solution 1 for DetPermanentApprox.Main.lemma_3_5_ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:36:58.047065+00:00
-- url     : https://prove2.me/submissions/9fce4418-5574-4ea7-82c3-be2a6e76d4b2

import Mathlib
import Theorems.hex_da.hex_29.Thm_DetPermanentApprox_Main_lemma_3_4

open scoped BigOperators
open DetPermanentApprox.Main Matrix
set_option linter.unusedSectionVars false

namespace DetPermanentApprox.Main.HALF

variable {I : Type} [Fintype I] [DecidableEq I]
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

noncomputable def cn (x : I → ℂ) : ℝ := Real.sqrt (∑ p, ‖x p‖ ^ 2)

lemma cn_nonneg (x : I → ℂ) : 0 ≤ cn x := Real.sqrt_nonneg _

lemma cn_sq (x : I → ℂ) : cn x ^ 2 = ∑ p, ‖x p‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_le_cn (x : I → ℂ) (p : I) : ‖x p‖ ≤ cn x := by
  unfold cn
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun p => ‖x p‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

/-- complex Cauchy–Schwarz for the bilinear pairing -/
lemma norm_dot_le (a b : I → ℂ) : ‖a ⬝ᵥ b‖ ≤ cn a * cn b := by
  unfold dotProduct cn
  calc ‖∑ p, a p * b p‖ ≤ ∑ p, ‖a p‖ * ‖b p‖ := by
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun p _ => (norm_mul _ _).le
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma cn_eq (x : I → ℂ) : cn x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ I)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma cn_add (x y : I → ℂ) : cn (x + y) ≤ cn x + cn y := by
  rw [cn_eq, cn_eq, cn_eq, WithLp.toLp_add]; exact norm_add_le _ _

def OpB (A : Matrix I I ℂ) (c : ℝ) : Prop := ∀ x : I → ℂ, cn (A *ᵥ x) ≤ c * cn x

/-- domination of a complex matrix by a nonnegative real matrix with a Euclidean bound -/
lemma opB_of_dom (A : Matrix I I ℂ) (B : Matrix I I ℝ) (b c : ℝ) (hc : 0 ≤ c)
    (hB : EuclideanBound B b)
    (hAB : ∀ p q, ‖A p q‖ ≤ c * B p q) : OpB A (c * b) := by
  intro x
  set ax : I → ℝ := fun q => ‖x q‖
  have hax : squaredNorm ax = ∑ p, ‖x p‖ ^ 2 := rfl
  have hpt : ∀ p, ‖(A *ᵥ x) p‖ ≤ c * (B *ᵥ ax) p := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    calc ‖∑ q, A p q * x q‖ ≤ ∑ q, ‖A p q‖ * ‖x q‖ := by
          refine (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun q _ => (norm_mul _ _).le
      _ ≤ ∑ q, c * B p q * ax q := Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_right (hAB p q) (norm_nonneg _)
      _ = c * ∑ q, B p q * ax q := by rw [Finset.mul_sum]; simp [mul_assoc]
  have h1 : ∑ p, ‖(A *ᵥ x) p‖ ^ 2 ≤ c ^ 2 * squaredNorm (B *ᵥ ax) := by
    unfold squaredNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
  unfold cn
  calc Real.sqrt (∑ p, ‖(A *ᵥ x) p‖ ^ 2) ≤ Real.sqrt (c ^ 2 * squaredNorm (B *ᵥ ax)) :=
        Real.sqrt_le_sqrt h1
    _ = c * Real.sqrt (squaredNorm (B *ᵥ ax)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    _ ≤ c * (b * Real.sqrt (squaredNorm ax)) := mul_le_mul_of_nonneg_left (hB ax) hc
    _ = c * b * Real.sqrt (∑ p, ‖x p‖ ^ 2) := by rw [hax]; ring

lemma opB_add {A B : Matrix I I ℂ} {a b : ℝ} (hA : OpB A a) (hB : OpB B b) :
    OpB (A + B) (a + b) := by
  intro x
  rw [Matrix.add_mulVec]
  exact (cn_add _ _).trans (by have := hA x; have := hB x; linarith)


lemma star_dot_self (u : I → ℂ) : star u ⬝ᵥ u = ((cn u ^ 2 : ℝ) : ℂ) := by
  rw [cn_sq]; unfold dotProduct; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Complex.conj_mul']

lemma qf_identity (B : Matrix I I ℝ) (hBs : Bᵀ = B) (s : ℂ) (x : I → ℂ) :
    star x ⬝ᵥ ((1 + s • (B.map (fun t => (t : ℂ)) * B.map (fun t => (t : ℂ)))) *ᵥ x) =
      ((cn x ^ 2 : ℝ) : ℂ) + s * ((cn (B.map (fun t => (t : ℂ)) *ᵥ x) ^ 2 : ℝ) : ℂ) := by
  set Bc := B.map (fun t => (t : ℂ))
  have hH : Bcᴴ = Bc := by
    ext i j
    simp only [Bc, conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
    have := congrFun (congrFun hBs i) j
    simp only [transpose_apply] at this
    rw [this]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_dot_self]
  have : star x ᵥ* Bc = star (Bc *ᵥ x) := by rw [Matrix.star_mulVec, hH]
  rw [this, star_dot_self, smul_eq_mul]

lemma qf_re_lower (B : Matrix I I ℝ) (hBs : Bᵀ = B) (b : ℝ)
    (hB : OpB (B.map (fun t => (t : ℂ))) b) (hb : 0 ≤ b) (s : ℂ) (x : I → ℂ) :
    (1 + min 0 s.re * b ^ 2) * cn x ^ 2 ≤
      (star x ⬝ᵥ ((1 + s • (B.map (fun t => (t : ℂ)) * B.map (fun t => (t : ℂ)))) *ᵥ x)).re := by
  rw [qf_identity B hBs s x]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h1 : cn (B.map (fun t => (t : ℂ)) *ᵥ x) ^ 2 ≤ b ^ 2 * cn x ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (cn_nonneg _) (hB x) 2
  have h2 : min 0 s.re ≤ s.re := min_le_right _ _
  have h3 : min 0 s.re ≤ 0 := min_le_left _ _
  have h4 : 0 ≤ cn (B.map (fun t => (t : ℂ)) *ᵥ x) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonpos_left h1 h3]

lemma qf_kernel (B : Matrix I I ℝ) (hBs : Bᵀ = B) (b : ℝ)
    (hB : OpB (B.map (fun t => (t : ℂ))) b) (hb : 0 ≤ b) (s : ℂ)
    (hκ : 0 < 1 + min 0 s.re * b ^ 2) :
    IsUnit (1 + s • (B.map (fun t => (t : ℂ)) * B.map (fun t => (t : ℂ)))).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  have h := qf_re_lower B hBs b hB hb s x
  rw [hx, dotProduct_zero, Complex.zero_re] at h
  have : cn x ^ 2 ≤ 0 := by nlinarith [sq_nonneg (cn x)]
  have hc : cn x = 0 := by nlinarith [cn_nonneg x]
  apply hx0
  funext p
  have := norm_le_cn x p
  rw [hc] at this
  simpa using le_antisymm this (norm_nonneg _)

lemma qf_bound (B : Matrix I I ℝ) (hBs : Bᵀ = B) (b : ℝ)
    (hB : OpB (B.map (fun t => (t : ℂ))) b) (hb : 0 ≤ b) (s : ℂ)
    (hκ : 0 < 1 + min 0 s.re * b ^ 2) (r : I) (x : I → ℂ)
    (hx : (1 + s • (B.map (fun t => (t : ℂ)) * B.map (fun t => (t : ℂ)))) *ᵥ x = Pi.single r 1) :
    cn x ≤ 1 / (1 + min 0 s.re * b ^ 2) := by
  have h := qf_re_lower B hBs b hB hb s x
  rw [hx] at h
  have h2 : (star x ⬝ᵥ (Pi.single r (1 : ℂ))).re ≤ cn x := by
    rw [dotProduct_single, mul_one]
    refine (Complex.re_le_norm _).trans ?_
    rw [Pi.star_apply, norm_star]; exact norm_le_cn x r
  rw [le_div_iff₀ hκ]
  have hc := cn_nonneg x
  rcases hc.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · nlinarith

def emptyMatching (G : Graph V E) : Matching G := ⟨∅, by intro e he; simp at he⟩

lemma complexZ_empty (G : Graph V E) (w : E → ℂ) : complexZ G ∅ w = 1 := by
  unfold complexZ
  rw [Finset.sum_eq_single (emptyMatching G)]
  · simp [emptyMatching]
  · intro M _ hM
    rw [if_neg]
    intro h
    have : M.val.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0; apply hM; exact Subtype.ext h0
    obtain ⟨e, he⟩ := this
    induction hx : G.ends e using Sym2.ind with
    | _ a b =>
      have := h e he a (by rw [hx]; exact Sym2.mem_mk_left a b)
      simp at this
  · simp

lemma complexZ_zero (G : Graph V E) (S : Finset V) (w : E → ℝ) :
    complexZ G S (fun e => 0 * (w e : ℂ)) = 1 := by
  unfold complexZ
  rw [Finset.sum_eq_single (emptyMatching G)]
  · simp [emptyMatching]
  · intro M _ hM
    have : M.val.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0; apply hM; exact Subtype.ext h0
    obtain ⟨e, he⟩ := this
    split_ifs
    · exact Finset.prod_eq_zero he (by simp)
    · rfl
  · simp

lemma complexZ_diff (G : Graph V E) (S : Finset V) (w : E → ℝ) :
    Differentiable ℂ (fun s : ℂ => complexZ G S (fun e => s * (w e : ℂ))) := by
  unfold complexZ
  refine Differentiable.fun_sum fun M _ => ?_
  split_ifs
  · fun_prop
  · fun_prop

lemma pathMatrix_symm (G : Graph V E) (S : Finset V) (v : V) (w : E → ℝ) :
    (pathMatrix G S v w)ᵀ = pathMatrix G S v w := by
  ext p q
  simp only [transpose_apply, pathMatrix]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ExtendsBy G p q e ∨ ExtendsBy G q p e
  · rw [if_pos h, if_pos (Or.comm.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (Or.comm.1 h'))]


open Filter Topology

noncomputable def kap (b : ℝ) (s : ℂ) : ℝ := 1 + min 0 s.re * b ^ 2

lemma kap_cont (b : ℝ) : Continuous (kap b) := by
  unfold kap
  exact continuous_const.add ((continuous_const.min Complex.continuous_re).mul continuous_const)

lemma inv_vec (M : Matrix I I ℂ) (h : IsUnit M.det) (r : I) :
    M *ᵥ (M⁻¹ *ᵥ Pi.single r 1) = Pi.single r 1 ∧ (M⁻¹ *ᵥ Pi.single r 1) r = M⁻¹ r r := by
  constructor
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M h, Matrix.one_mulVec]
  · simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Path-matrix data at weights `w`: the ratio is a diagonal resolvent entry. -/
lemma ml_ratio (G : Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (w : E → ℝ) (hw : ∀ e, 0 < w e) (b : ℝ) (hb : 0 ≤ b)
    (hB : ∀ (S : Finset V) (v : V), v ∈ S →
      OpB ((pathMatrix G S v w).map (fun t => (t : ℂ))) b)
    (S : Finset V) (v : V) (hv : v ∈ S) (s : ℂ) (hκ : 0 < kap b s)
    (hZ : complexZ G S (fun e => s * (w e : ℂ)) ≠ 0) :
    ∃ x : Path G S v → ℂ,
      (1 + s • ((pathMatrix G S v w).map (fun t => (t : ℂ)) *
        (pathMatrix G S v w).map (fun t => (t : ℂ)))) *ᵥ x = Pi.single (rootPath G S v hv) 1 ∧
      complexZ G (S.erase v) (fun e => s * (w e : ℂ)) / complexZ G S (fun e => s * (w e : ℂ)) =
        x (rootPath G S v hv) ∧
      cn x ≤ 1 / kap b s := by
  have hdet := qf_kernel (pathMatrix G S v w) (pathMatrix_symm G S v w) b (hB S v hv) hb s hκ
  have h34 := lemma_3_4 G hG hN w hw S v hv
  simp only at h34
  have hr := h34.1 s hZ hdet
  obtain ⟨h1, h2⟩ := inv_vec _ hdet (rootPath G S v hv)
  refine ⟨_, h1, by rw [hr, h2], ?_⟩
  exact qf_bound (pathMatrix G S v w) (pathMatrix_symm G S v w) b (hB S v hv) hb s hκ _ _ h1

lemma ml_nonvanish (G : Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (w : E → ℝ) (hw : ∀ e, 0 < w e) (b : ℝ) (hb : 0 ≤ b)
    (hB : ∀ (S : Finset V) (v : V), v ∈ S →
      OpB ((pathMatrix G S v w).map (fun t => (t : ℂ))) b) :
    ∀ (S : Finset V) (s : ℂ), 0 < kap b s → complexZ G S (fun e => s * (w e : ℂ)) ≠ 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s0 hκ0 hZ0
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [complexZ_empty] at hZ0; exact one_ne_zero hZ0
    set f := fun s : ℂ => complexZ G S (fun e => s * (w e : ℂ)) with hfdef
    set g := fun s : ℂ => complexZ G (S.erase v) (fun e => s * (w e : ℂ)) with hgdef
    have hf : Differentiable ℂ f := complexZ_diff G S w
    have hg : Differentiable ℂ g := complexZ_diff G (S.erase v) w
    rcases (hf.analyticAt s0).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := f) (U := Set.univ)
        (fun z _ => hf.analyticAt z) isPreconnected_univ (Set.mem_univ s0) h (Set.mem_univ 0)
      simp [f, complexZ_zero] at this
    · have hk : ∀ᶠ s in 𝓝 s0, kap b s0 / 2 < kap b s :=
        (kap_cont b).continuousAt.eventually (lt_mem_nhds (by linarith))
      have hev : ∀ᶠ s in 𝓝[≠] s0, ‖g s‖ ≤ (2 / kap b s0) * ‖f s‖ := by
        filter_upwards [h, nhdsWithin_le_nhds hk] with s hs hks
        obtain ⟨x, -, hratio, hx⟩ := ml_ratio G hG hN w hw b hb hB S v hv s (by linarith) hs
        have h1 : ‖g s / f s‖ ≤ 2 / kap b s0 := by
          change ‖complexZ G (S.erase v) (fun e => s * (w e : ℂ)) /
            complexZ G S (fun e => s * (w e : ℂ))‖ ≤ _
          rw [hratio]
          refine (norm_le_cn x _).trans (hx.trans ?_)
          rw [div_le_div_iff₀ (by linarith) hκ0]
          linarith
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hs)] at h1
        linarith
      have := le_of_tendsto_of_tendsto
        (hg.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hf.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul _) hev
      have hf0 : f s0 = 0 := hZ0
      rw [hf0, norm_zero, mul_zero] at this
      exact ih (S.erase v) (Finset.erase_ssubset hv) s0 hκ0 (norm_le_zero_iff.1 this)


lemma sym_M (B : Matrix I I ℝ) (hBs : Bᵀ = B) (s : ℂ) :
    (1 + s • (B.map (fun t => (t : ℂ)) * B.map (fun t => (t : ℂ))))ᵀ =
      1 + s • (B.map (fun t => (t : ℂ)) * B.map (fun t => (t : ℂ))) := by
  rw [transpose_add, transpose_one, transpose_smul, transpose_mul, ← transpose_map, hBs]

lemma perturb (B0 B1 : Matrix I I ℝ) (h0s : B0ᵀ = B0) (s : ℂ) (b0 b1 d : ℝ)
    (hb0 : 0 ≤ b0) (hd : 0 ≤ d)
    (hB0 : OpB (B0.map (fun t => (t : ℂ))) b0) (hB1 : OpB (B1.map (fun t => (t : ℂ))) b1)
    (hD : OpB (B0.map (fun t => (t : ℂ)) - B1.map (fun t => (t : ℂ))) d)
    (r : I) (x0 x1 : I → ℂ)
    (hx0 : (1 + s • (B0.map (fun t => (t : ℂ)) * B0.map (fun t => (t : ℂ)))) *ᵥ x0 = Pi.single r 1)
    (hx1 : (1 + s • (B1.map (fun t => (t : ℂ)) * B1.map (fun t => (t : ℂ)))) *ᵥ x1 = Pi.single r 1) :
    ‖x1 r - x0 r‖ ≤ ‖s‖ * cn x0 * cn x1 * (d * (b0 + b1)) := by
  set C0 := B0.map (fun t => (t : ℂ))
  set C1 := B1.map (fun t => (t : ℂ))
  set M0 := 1 + s • (C0 * C0)
  set M1 := 1 + s • (C1 * C1)
  have hM0 : M0ᵀ = M0 := sym_M B0 h0s s
  have e1 : x0 ⬝ᵥ (M0 *ᵥ x1) = x1 r := by
    rw [Matrix.dotProduct_mulVec, ← hM0, Matrix.vecMul_transpose, hx0, single_dotProduct,
      one_mul]
  have e2 : x0 ⬝ᵥ (M1 *ᵥ x1) = x0 r := by
    rw [hx1, dotProduct_single, mul_one]
  have hdiff : M0 - M1 = s • (C0 * (C0 - C1) + (C0 - C1) * C1) := by
    simp only [M0, M1, Matrix.mul_sub, Matrix.sub_mul]
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    congr 1; abel
  have e3 : x1 r - x0 r = s * (x0 ⬝ᵥ ((C0 * (C0 - C1) + (C0 - C1) * C1) *ᵥ x1)) := by
    rw [← e1, ← e2, ← dotProduct_sub, ← Matrix.sub_mulVec, hdiff, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [e3, norm_mul]
  have hc1 : cn ((C0 * (C0 - C1) + (C0 - C1) * C1) *ᵥ x1) ≤ d * (b0 + b1) * cn x1 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine (cn_add _ _).trans ?_
    have a1 := hB0 ((C0 - C1) *ᵥ x1)
    have a2 := hD x1
    have a3 := hD (C1 *ᵥ x1)
    have a4 := hB1 x1
    have := mul_le_mul_of_nonneg_left a2 hb0
    have := mul_le_mul_of_nonneg_left a4 hd
    nlinarith
  have := norm_dot_le x0 ((C0 * (C0 - C1) + (C0 - C1) * C1) *ᵥ x1)
  have h0 := cn_nonneg x0
  calc ‖s‖ * ‖x0 ⬝ᵥ ((C0 * (C0 - C1) + (C0 - C1) * C1) *ᵥ x1)‖
      ≤ ‖s‖ * (cn x0 * (d * (b0 + b1) * cn x1)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left hc1 h0)) (norm_nonneg _)
    _ = _ := by ring


lemma pathMatrix_nonneg (G : Graph V E) (S : Finset V) (v : V) (w : E → ℝ) (p q : Path G S v) :
    0 ≤ pathMatrix G S v w p q := by
  unfold pathMatrix
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

lemma pathMatrix_le (G : Graph V E) (S : Finset V) (v : V) (w0 w1 : E → ℝ) (c : ℝ)
    (h : ∀ e, Real.sqrt (w1 e) ≤ c * Real.sqrt (w0 e)) (p q : Path G S v) :
    pathMatrix G S v w1 p q ≤ c * pathMatrix G S v w0 p q := by
  unfold pathMatrix
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact h e
  · simp

lemma pathMatrix_sub (G : Graph V E) (S : Finset V) (v : V) (w0 w1 : E → ℝ) (m : ℝ)
    (h : ∀ e, |Real.sqrt (w1 e) - Real.sqrt (w0 e)| ≤ m * Real.sqrt (w0 e)) (p q : Path G S v) :
    |pathMatrix G S v w1 p q - pathMatrix G S v w0 p q| ≤ m * pathMatrix G S v w0 p q := by
  unfold pathMatrix
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  split_ifs
  · exact h e
  · simp

lemma abs_exp_sub_one_le' (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
  · rw [abs_of_neg ht, abs_of_nonpos (by linarith [Real.exp_lt_one_iff.2 ht])]
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (-t)
    have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t, Real.exp_pos (-t)]

lemma sqrt_expW (y : E → ℝ) (e : E) : Real.sqrt (expWeights y e) = Real.exp (y e / 2) := by
  unfold expWeights; rw [Real.exp_half]

lemma expW_shift_le (y σ : E → ℝ) (hσ : ∀ f, |σ f| ≤ 1) (ε : ℝ) (e : E) :
    Real.sqrt (expWeights (y + ε • σ) e) ≤ Real.exp (|ε| / 2) * Real.sqrt (expWeights y e) := by
  rw [sqrt_expW, sqrt_expW, ← Real.exp_add]
  apply Real.exp_le_exp.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ε * σ e ≤ |ε| := by
    calc ε * σ e ≤ |ε * σ e| := le_abs_self _
      _ = |ε| * |σ e| := abs_mul _ _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (hσ e) (abs_nonneg _)
      _ = |ε| := mul_one _
  linarith

lemma expW_shift_sub (y σ : E → ℝ) (hσ : ∀ f, |σ f| ≤ 1) (ε : ℝ) (e : E) :
    |Real.sqrt (expWeights (y + ε • σ) e) - Real.sqrt (expWeights y e)| ≤
      (Real.exp (|ε| / 2) - 1) * Real.sqrt (expWeights y e) := by
  rw [sqrt_expW, sqrt_expW]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : Real.exp ((y e + ε * σ e) / 2) - Real.exp (y e / 2) =
      Real.exp (y e / 2) * (Real.exp (ε * σ e / 2) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [this, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_exp_sub_one_le' _).trans ?_) (Real.exp_pos _).le
  have : |ε * σ e / 2| ≤ |ε| / 2 := by
    rw [abs_div, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left (hσ e) (abs_nonneg ε)
    linarith
  linarith [Real.exp_le_exp.2 this]

lemma norm_map_ofReal {J : Type} (B : Matrix J J ℝ) (p q : J) :
    ‖B.map (fun t => (t : ℂ)) p q‖ = |B p q| := by
  simp [Complex.norm_real]

/-- operator bounds at the perturbed exponential weights -/
lemma opB_shift (G : Graph V E) (S : Finset V) (v : V) (y σ : E → ℝ) (hσ : ∀ f, |σ f| ≤ 1)
    (ε b : ℝ) (hB : EuclideanBound (pathMatrix G S v (expWeights y)) b) :
    OpB ((pathMatrix G S v (expWeights y)).map (fun t => (t : ℂ))) b ∧
    OpB ((pathMatrix G S v (expWeights (y + ε • σ))).map (fun t => (t : ℂ)))
      (Real.exp (|ε| / 2) * b) ∧
    OpB ((pathMatrix G S v (expWeights y)).map (fun t => (t : ℂ)) -
        (pathMatrix G S v (expWeights (y + ε • σ))).map (fun t => (t : ℂ)))
      ((Real.exp (|ε| / 2) - 1) * b) := by
  have hc1 : 0 ≤ Real.exp (|ε| / 2) - 1 := by
    have := Real.add_one_le_exp (|ε| / 2); have := abs_nonneg ε; linarith
  refine ⟨?_, ?_, ?_⟩
  · have := opB_of_dom ((pathMatrix G S v (expWeights y)).map (fun t => (t : ℂ))) _ b 1 zero_le_one
      hB (fun p q => by rw [norm_map_ofReal, abs_of_nonneg (pathMatrix_nonneg _ _ _ _ _ _)]; simp)
    simpa using this
  · refine opB_of_dom _ _ b _ (Real.exp_pos _).le hB (fun p q => ?_)
    rw [norm_map_ofReal, abs_of_nonneg (pathMatrix_nonneg _ _ _ _ _ _)]
    exact pathMatrix_le G S v _ _ _ (expW_shift_le y σ hσ ε) p q
  · refine opB_of_dom _ _ b _ hc1 hB (fun p q => ?_)
    have : (((pathMatrix G S v (expWeights y)).map (fun t => (t : ℂ)) -
        (pathMatrix G S v (expWeights (y + ε • σ))).map (fun t => (t : ℂ))) p q) =
        (((pathMatrix G S v (expWeights y) - pathMatrix G S v (expWeights (y + ε • σ))) p q : ℝ) : ℂ) := by
      simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, Matrix.sub_apply, abs_sub_comm]
    exact pathMatrix_sub G S v _ _ _ (expW_shift_sub y σ hσ ε) p q

lemma tau_eq (K : ℚ) (z : ℂ) : tau K z = (((1 / (4 * (K:ℝ)) : ℝ)) : ℂ) * (z / (1 - z)) := by
  unfold tau rho; push_cast; ring

lemma tau_re (K : ℚ) (hK : 1 ≤ K) (z : ℂ) (hz : ‖z‖ < 1) : -(1 / (8 * (K:ℝ))) < (tau K z).re := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  rw [tau_eq, Complex.re_ofReal_mul]
  have hz2 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have hd : 0 < Complex.normSq (1 - z) := by
    rw [Complex.normSq_pos, sub_ne_zero]; intro h; rw [← h] at hz; simp at hz
  have hre : -(1/2:ℝ) < (z / (1 - z)).re := by
    rw [Complex.div_re, ← add_div, lt_div_iff₀ hd]
    rw [Complex.normSq_apply] at hd ⊢
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  have h4 : 0 < 1 / (4 * (K:ℝ)) := by positivity
  have : -(1 / (8 * (K:ℝ))) = 1 / (4 * K) * (-(1/2)) := by field_simp; ring
  rw [this]
  exact mul_lt_mul_of_pos_left hre h4

lemma radius_eq (K : ℚ) (hK : 1 ≤ K) : radius K = (8 * (K:ℝ) + 1) / (8 * K + 2) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  unfold radius zstar; push_cast; field_simp; ring

lemma radius_lt_one (K : ℚ) (hK : 1 ≤ K) : radius K < 1 := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  rw [radius_eq K hK, div_lt_one (by linarith)]; linarith

lemma tau_norm (K : ℚ) (hK : 1 ≤ K) (z : ℂ) (hz : ‖z‖ ≤ radius K) : ‖tau K z‖ ≤ 9 / 4 := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hR := radius_eq K hK
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (radius_lt_one K hK)
  have h1z : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1:ℂ) z; simpa using this
  have hpos : 0 < ‖1 - z‖ := by linarith
  rw [tau_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < 1 / (4 * K)), ← mul_div_assoc, div_le_iff₀ hpos]
  rw [hR, le_div_iff₀ (by linarith)] at hz
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg z]

/-- lower bound on `kap` at `τ` for the bound `b = 2 √K c`. -/
lemma kap_tau (K : ℚ) (hK : 1 ≤ K) (s : ℂ) (hs : -(1 / (8 * (K:ℝ))) < s.re) (c : ℝ) :
    1 - c ^ 2 / 2 ≤ 1 + min 0 s.re * (2 * Real.sqrt K * c) ^ 2 := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hsq : (2 * Real.sqrt K * c) ^ 2 = 4 * K * c ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [hsq]
  have hm : -(1 / (8 * (K:ℝ))) ≤ min 0 s.re := le_min (by
    have : 0 < 1 / (8 * (K:ℝ)) := by positivity
    linarith) hs.le
  have h0 : 0 ≤ 4 * (K:ℝ) * c ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right hm h0
  have : -(1 / (8 * (K:ℝ))) * (4 * K * c ^ 2) = - (c ^ 2 / 2) := by field_simp; ring
  linarith


lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

lemma exp_sub_one_le_mul (t : ℝ) (ht : 0 ≤ t) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos t, Real.exp_pos (-t)]

theorem main {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ) (hy : y ∈ degreeRegion G (K : ℝ)) :
    (∀ (S : Finset V) (z : ℂ), ‖z‖ < 1 →
      complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ)) ≠ 0) ∧
    (∀ (S : Finset V) (v : V), v ∈ S → ∀ z : ℂ, ‖z‖ ≤ radius K →
      ‖complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y e) : ℂ)) /
        complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ))‖ ≤ 2) ∧
    (∀ (S : Finset V) (v : V), v ∈ S → ∀ (σ : E → ℝ), (∀ f, σ f = -1 ∨ σ f = 1) →
      ∀ z : ℂ, ‖z‖ ≤ radius K →
      ‖∑ f, (σ f : ℂ) * partialC (fun y' : E → ℝ =>
          complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y' e) : ℂ)) /
            complexZ G S (fun e => tau K z * (Real.exp (y' e) : ℂ))) y f‖ ≤ 36 * (K : ℝ)) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  set b0 : ℝ := 2 * Real.sqrt K with hb0def
  have hb0 : 0 ≤ b0 := by positivity
  have hw0 : ∀ e, 0 < expWeights y e := fun e => Real.exp_pos _
  have hEB : ∀ (S : Finset V) (v : V), v ∈ S →
      EuclideanBound (pathMatrix G S v (expWeights y)) b0 := by
    intro S v hv
    have h := lemma_3_4 G hG hN (expWeights y) hw0 S v hv
    simp only at h
    exact h.2 K y hK hy rfl
  have hOp0 : ∀ (S : Finset V) (v : V), v ∈ S →
      OpB ((pathMatrix G S v (expWeights y)).map (fun t => (t : ℂ))) b0 := fun S v hv =>
    (opB_shift G S v y 0 (fun _ => by simp) 0 b0 (hEB S v hv)).1
  have hkap0 : ∀ z : ℂ, ‖z‖ < 1 → 1 / 2 ≤ kap b0 (tau K z) := by
    intro z hz
    have := kap_tau K hK (tau K z) (tau_re K hK z hz) 1
    unfold kap; rw [hb0def]; rw [mul_one] at this; linarith
  have hnv0 : ∀ (S : Finset V) (z : ℂ), ‖z‖ < 1 →
      complexZ G S (fun e => tau K z * ((expWeights y e : ℝ) : ℂ)) ≠ 0 := fun S z hz =>
    ml_nonvanish G hG hN (expWeights y) hw0 b0 hb0 hOp0 S (tau K z) (by linarith [hkap0 z hz])
  refine ⟨fun S z hz => hnv0 S z hz, ?_, ?_⟩
  · intro S v hv z hz
    have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (radius_lt_one K hK)
    obtain ⟨x, -, hr, hx⟩ := ml_ratio G hG hN (expWeights y) hw0 b0 hb0 hOp0 S v hv (tau K z)
      (by linarith [hkap0 z hz1]) (hnv0 S z hz1)
    have hr' : complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y e) : ℂ)) /
        complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ)) = x (rootPath G S v hv) := hr
    rw [hr']
    refine (norm_le_cn x _).trans (hx.trans ?_)
    have := hkap0 z hz1
    rw [div_le_iff₀ (by linarith)]; linarith
  · intro S v hv σ hσ z hz
    have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (radius_lt_one K hK)
    have hσ' : ∀ f, |σ f| ≤ 1 := fun f => by rcases hσ f with h | h <;> simp [h]
    set τ := tau K z with hτ
    have hτn : ‖τ‖ ≤ 9 / 4 := tau_norm K hK z hz
    have hτre : -(1 / (8 * (K:ℝ))) < τ.re := tau_re K hK z hz1
    set F : (E → ℝ) → ℂ := fun y' : E → ℝ =>
      complexZ G (S.erase v) (fun e => τ * (Real.exp (y' e) : ℂ)) /
        complexZ G S (fun e => τ * (Real.exp (y' e) : ℂ)) with hF
    have hsum : ∑ f, (σ f : ℂ) * partialC F y f = fderiv ℝ F y σ := by
      unfold partialC
      conv_rhs => rw [show σ = ∑ f, σ f • (Pi.single f (1:ℝ) : E → ℝ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, Complex.real_smul]
    rw [hsum]
    have hK36 : (0:ℝ) ≤ 36 * K := by linarith
    by_cases hd : DifferentiableAt ℝ F y
    swap
    · rw [fderiv_zero_of_not_differentiableAt hd]; simpa using hK36
    set L := fderiv ℝ F y
    set γ : ℝ → (E → ℝ) := fun ε => y + ε • σ with hγ
    have hγd : HasDerivAt γ σ 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const σ).const_add y
      simpa [hγ] using this
    have hγ0 : γ 0 = y := by simp [hγ]
    have hL : HasFDerivAt F L (γ 0) := by rw [hγ0]; exact hd.hasFDerivAt
    have hg : HasDerivAt (F ∘ γ) (L σ) 0 := hL.comp_hasDerivAt 0 hγd
    have hslope := hasDerivAt_iff_tendsto_slope.1 hg
    -- data at ε = 0
    obtain ⟨x0, hx0, hr0, hc0⟩ := ml_ratio G hG hN (expWeights y) hw0 b0 hb0 hOp0 S v hv τ
      (by linarith [hkap0 z hz1]) (hnv0 S z hz1)
    have hc0' : cn x0 ≤ 2 := by
      refine hc0.trans ?_
      have := hkap0 z hz1
      rw [div_le_iff₀ (by linarith)]; linarith
    have hF0 : (F ∘ γ) 0 = x0 (rootPath G S v hv) := by
      rw [Function.comp_apply, hγ0]; exact hr0
    set h : ℝ → ℝ := fun ε => 9 / 4 * 2 * (2 / (2 - Real.exp |ε|)) * (4 * K * Real.exp |ε|) with hh
    have hev : ∀ᶠ ε in nhdsWithin (0:ℝ) {0}ᶜ, ‖slope (F ∘ γ) 0 ε‖ ≤ h ε := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with ε hε hne
      have hε' : |ε| < 1 / 2 := by simpa [Real.dist_eq] using hε
      have hεpos : 0 < |ε| := abs_pos.2 hne
      set c := Real.exp (|ε| / 2) with hc
      have hc2 : c ^ 2 = Real.exp |ε| := by rw [hc, sq, ← Real.exp_add]; ring_nf
      have hE2 : Real.exp |ε| < 2 :=
        lt_of_le_of_lt (Real.exp_le_exp.2 hε'.le) exp_half_lt_two
      have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
      have hOpε : ∀ (S' : Finset V) (v' : V), v' ∈ S' →
          OpB ((pathMatrix G S' v' (expWeights (y + ε • σ))).map (fun t => (t : ℂ))) (c * b0) :=
        fun S' v' hv' => (opB_shift G S' v' y σ hσ' ε b0 (hEB S' v' hv')).2.1
      have hbε : 0 ≤ c * b0 := by positivity
      have hkapε : 1 - Real.exp |ε| / 2 ≤ kap (c * b0) τ := by
        have := kap_tau K hK τ hτre c
        unfold kap; rw [hb0def, ← hc2]; nlinarith
      have hwε : ∀ e, 0 < expWeights (y + ε • σ) e := fun e => Real.exp_pos _
      have hkpos : 0 < kap (c * b0) τ := by linarith
      obtain ⟨x1, hx1, hr1, hc1'⟩ := ml_ratio G hG hN (expWeights (y + ε • σ)) hwε (c * b0) hbε hOpε
        S v hv τ hkpos (ml_nonvanish G hG hN _ hwε (c * b0) hbε hOpε S τ hkpos)
      have hFε : (F ∘ γ) ε = x1 (rootPath G S v hv) := hr1
      have hops := opB_shift G S v y σ hσ' ε b0 (hEB S v hv)
      have hpert := perturb (pathMatrix G S v (expWeights y)) (pathMatrix G S v (expWeights (y + ε • σ)))
        (pathMatrix_symm G S v _) τ b0 (c * b0) ((c - 1) * b0) hb0 (by nlinarith) hops.1 hops.2.1
        hops.2.2 (rootPath G S v hv) x0 x1 hx0 hx1
      have hD : (c - 1) * b0 * (b0 + c * b0) = 4 * K * (Real.exp |ε| - 1) := by
        have : b0 ^ 2 = 4 * K := by
          rw [hb0def, mul_pow, Real.sq_sqrt (by linarith)]; ring
        rw [← hc2]; linear_combination (c ^ 2 - 1) * this
      rw [hD] at hpert
      have hx1b : cn x1 ≤ 2 / (2 - Real.exp |ε|) := by
        refine hc1'.trans ?_
        rw [div_le_div_iff₀ hkpos (by linarith)]; linarith
      have hEm := exp_sub_one_le_mul |ε| (abs_nonneg ε)
      rw [slope_def_module, hFε, hF0, norm_smul, norm_inv, Real.norm_eq_abs, sub_zero]
      rw [inv_mul_le_iff₀ hεpos]
      have hE1 : 0 ≤ Real.exp |ε| - 1 := by linarith [Real.one_le_exp (abs_nonneg ε)]
      have hA : 0 ≤ 2 / (2 - Real.exp |ε|) := div_nonneg (by norm_num) (by linarith)
      calc ‖x1 (rootPath G S v hv) - x0 (rootPath G S v hv)‖
          ≤ ‖τ‖ * cn x0 * cn x1 * (4 * K * (Real.exp |ε| - 1)) := hpert
        _ ≤ 9 / 4 * 2 * (2 / (2 - Real.exp |ε|)) * (4 * K * (|ε| * Real.exp |ε|)) := by
          gcongr
          all_goals exact cn_nonneg _
        _ = |ε| * h ε := by rw [hh]; ring
    have hcont : ContinuousAt h 0 := by
      rw [hh]
      refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const
        (ContinuousAt.div continuousAt_const (by fun_prop) (by simp; norm_num))) (by fun_prop)
    have := le_of_tendsto_of_tendsto hslope.norm (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    have h0 : h 0 = 36 * K := by rw [hh]; simp; ring
    rwa [h0] at this

end DetPermanentApprox.Main.HALF

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DetPermanentApprox.Main.Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ) (hy : y ∈ degreeRegion G (K : ℝ)) :
    (∀ (S : Finset V) (z : ℂ), ‖z‖ < 1 →
      complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ)) ≠ 0) ∧
    (∀ (S : Finset V) (v : V), v ∈ S → ∀ z : ℂ, ‖z‖ ≤ radius K →
      ‖complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y e) : ℂ)) /
        complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ))‖ ≤ 2) ∧
    (∀ (S : Finset V) (v : V), v ∈ S → ∀ (σ : E → ℝ), (∀ f, σ f = -1 ∨ σ f = 1) →
      ∀ z : ℂ, ‖z‖ ≤ radius K →
      ‖∑ f, (σ f : ℂ) * partialC (fun y' : E → ℝ =>
          complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y' e) : ℂ)) /
            complexZ G S (fun e => tau K z * (Real.exp (y' e) : ℂ))) y f‖ ≤ 36 * (K : ℝ)) :=
  DetPermanentApprox.Main.HALF.main G hG hN K hK y hy
