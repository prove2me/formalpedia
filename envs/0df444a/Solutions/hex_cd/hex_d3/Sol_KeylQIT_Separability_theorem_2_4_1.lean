-- Prove2me | solution 1 for KeylQIT.Separability.theorem_2_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:29:23.606154+00:00
-- url     : https://prove2.me/submissions/6313a020-46be-4e6f-842f-f906b8c732d6

import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_b6.hex_6a.Def_EquivPosMaps_TwoPositive_Basic

open scoped Matrix ComplexOrder Kronecker

namespace KQ
variable {H K : Type*} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

def idT (T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ) :
    Matrix (H × K) (H × K) ℂ →ₗ[ℂ] Matrix (H × H) (H × H) ℂ where
  toFun := QAlgorithms.idTensorSuperop (R := H) (⇑T)
  map_add' X Y := by
    ext p q
    have : (Matrix.of fun i i' => (X + Y) (p.1, i) (q.1, i')) =
      (Matrix.of fun i i' => X (p.1, i) (q.1, i')) + (Matrix.of fun i i' => Y (p.1, i) (q.1, i')) := by
      ext i i'; rfl
    show (T (Matrix.of fun i i' => (X + Y) (p.1, i) (q.1, i'))) p.2 q.2 = _
    rw [this, map_add]; rfl
  map_smul' c X := by
    ext p q
    have : (Matrix.of fun i i' => (c • X) (p.1, i) (q.1, i')) =
      c • (Matrix.of fun i i' => X (p.1, i) (q.1, i')) := by
      ext i i'; rfl
    show (T (Matrix.of fun i i' => (c • X) (p.1, i) (q.1, i'))) p.2 q.2 = _
    rw [this, map_smul]; rfl

lemma idT_apply (T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ) (X) :
    idT T X = QAlgorithms.idTensorSuperop (R := H) (⇑T) X := rfl

lemma idT_kron (T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ) (A : Matrix H H ℂ) (B : Matrix K K ℂ) :
    idT T (Matrix.kronecker A B) = Matrix.kronecker A (T B) := by
  ext p q
  have : (Matrix.of fun i i' => (Matrix.kronecker A B) (p.1, i) (q.1, i')) = A p.1 q.1 • B := by
    ext i i'; simp [Matrix.kroneckerMap_apply]
  simp only [idT_apply, QAlgorithms.idTensorSuperop, Matrix.of_apply]
  rw [this, map_smul]
  simp [Matrix.kroneckerMap_apply]


lemma sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ j, ∑ l, ∑ i, ∑ k, f i j k l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ i, ∑ k, ∑ l, f i j k l = ∑ l, ∑ k, f i j k l := fun i => Finset.sum_comm
  simp_rw [this]
  exact Finset.sum_comm

/-- the map associated to `W` -/
def Tmap (W : Matrix (H × K) (H × K) ℂ) : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ where
  toFun B := Matrix.of fun i j => ∑ k, ∑ l, W (j, l) (i, k) * B k l
  map_add' B C := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma Tmap_apply (W : Matrix (H × K) (H × K) ℂ) (B : Matrix K K ℂ) (i j : H) :
    Tmap W B i j = ∑ k, ∑ l, W (j, l) (i, k) * B k l := rfl

lemma Tmap_rank_one (W : Matrix (H × K) (H × K) ℂ) (hW : W.IsHermitian)
    (hb : ∀ (a : H → ℂ) (b : K → ℂ),
      0 ≤ star (fun p : H × K => a p.1 * b p.2) ⬝ᵥ W.mulVec (fun p : H × K => a p.1 * b p.2))
    (u : K → ℂ) : (Tmap W (Matrix.vecMulVec u (star u))).PosSemidef := by
  have hH : (Tmap W (Matrix.vecMulVec u (star u))).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Tmap_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul']
    have h1 : ∀ p q, star (W p q) = W q p := fun p q => by
      have := congrFun (congrFun hW q) p
      simpa [Matrix.conjTranspose_apply] using this
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h1, star_star, mul_comm (star (u l))]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have := hb (star v) u
  convert this using 1
  simp only [dotProduct, Matrix.mulVec, Tmap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, star_mul', star_star]
  rw [sum4]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma Tmap_pos (W : Matrix (H × K) (H × K) ℂ) (hW : W.IsHermitian)
    (hb : ∀ (a : H → ℂ) (b : K → ℂ),
      0 ≤ star (fun p : H × K => a p.1 * b p.2) ⬝ᵥ W.mulVec (fun p : H × K => a p.1 * b p.2)) :
    EquivPosMaps.TwoPositive.IsPositiveMap (Tmap W) := by
  intro B hB
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hB
  rw [map_sum]
  exact Matrix.posSemidef_sum _ fun i _ => Tmap_rank_one W hW hb (v i)

lemma omega_eq (W : Matrix (H × K) (H × K) ℂ) (ρ : Matrix (H × K) (H × K) ℂ) :
    star (fun p : H × H => if p.1 = p.2 then (1 : ℂ) else 0) ⬝ᵥ
      (idT (Tmap W) ρ).mulVec (fun p : H × H => if p.1 = p.2 then 1 else 0)
      = (W * ρ).trace := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, idT_apply,
    QAlgorithms.idTensorSuperop, Matrix.of_apply, Tmap_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  simp [apply_ite, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [sum4]

lemma star_quad (W : Matrix (H × K) (H × K) ℂ) (hW : W.IsHermitian) (x : H × K → ℂ) :
    star (star x ⬝ᵥ W.mulVec x) = star x ⬝ᵥ W.mulVec x := by
  have h1 : ∀ p q, star (W p q) = W q p := fun p q => by
    have := congrFun (congrFun hW q) p
    simpa [Matrix.conjTranspose_apply] using this
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star, h1,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma hnorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : (star v ⬝ᵥ v) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]

lemma blockpos (W : Matrix (H × K) (H × K) ℂ) (hW : W.IsHermitian)
    (h : ∀ A : Matrix H H ℂ, ∀ B : Matrix K K ℂ, QAlgorithms.IsDensityMatrix A →
      QAlgorithms.IsDensityMatrix B → 0 ≤ ((W * Matrix.kronecker A B).trace).re)
    (a : H → ℂ) (b : K → ℂ) :
    0 ≤ star (fun p : H × K => a p.1 * b p.2) ⬝ᵥ W.mulVec (fun p : H × K => a p.1 * b p.2) := by
  set x : H × K → ℂ := fun p => a p.1 * b p.2 with hx
  set c := star x ⬝ᵥ W.mulVec x with hc
  have hreal : c.im = 0 := by
    have := star_quad W hW x
    have h2 := congrArg Complex.im this
    simp only [Complex.star_def, Complex.conj_im] at h2
    rw [hc]; linarith
  by_cases ha : ∑ i, ‖a i‖ ^ 2 = 0
  · have : ∀ i, a i = 0 := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖a i‖)).1 ha i (Finset.mem_univ _)
      simpa using h0
    have : x = 0 := by funext p; simp [hx, this]
    rw [hc, this]; simp
  by_cases hb : ∑ i, ‖b i‖ ^ 2 = 0
  · have : ∀ i, b i = 0 := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖b i‖)).1 hb i (Finset.mem_univ _)
      simpa using h0
    have : x = 0 := by funext p; simp [hx, this]
    rw [hc, this]; simp
  set s := ∑ i, ‖a i‖ ^ 2 with hs
  set t := ∑ i, ‖b i‖ ^ 2 with ht
  have hs0 : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm ha)
  have ht0 : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hb)
  have hA : QAlgorithms.IsDensityMatrix ((1 / (s : ℂ)) • Matrix.vecMulVec a (star a)) := by
    refine ⟨?_, ?_⟩
    · refine (Matrix.posSemidef_vecMulVec_self_star a).smul ?_
      have : (0 : ℂ) ≤ ((1 / s : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0:ℝ) ≤ 1 / s)
      simpa using this
    · rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, hnorm]
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      rw [← hs]; simp [this]
  have hB : QAlgorithms.IsDensityMatrix ((1 / (t : ℂ)) • Matrix.vecMulVec b (star b)) := by
    refine ⟨?_, ?_⟩
    · refine (Matrix.posSemidef_vecMulVec_self_star b).smul ?_
      have : (0 : ℂ) ≤ ((1 / t : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0:ℝ) ≤ 1 / t)
      simpa using this
    · rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, hnorm]
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      rw [← ht]; simp [this]
  have key := h _ _ hA hB
  have hkron : Matrix.kronecker ((1 / (s : ℂ)) • Matrix.vecMulVec a (star a))
      ((1 / (t : ℂ)) • Matrix.vecMulVec b (star b)) =
      ((1 / (s : ℂ)) * (1 / (t : ℂ))) • Matrix.vecMulVec x (star x) := by
    ext p q
    simp [Matrix.kroneckerMap_apply, hx, Matrix.vecMulVec_apply]
    ring
  rw [hkron, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at key
  have hc' : c = (c.re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have : (0:ℝ) ≤ (1 / s) * (1 / t) * c.re := by
    have := key
    simp only [smul_eq_mul] at this
    have e : (1 / (s : ℂ)) * (1 / (t : ℂ)) * c = (((1 / s) * (1 / t) * c.re : ℝ) : ℂ) := by
      rw [hc']; push_cast; simp
    rw [show star x ⬝ᵥ W.mulVec x = c from rfl, e] at this
    simpa using this
  have hre : 0 ≤ c.re := by
    have hp : 0 < (1 / s) * (1 / t) := by positivity
    exact (mul_nonneg_iff_of_pos_left hp).1 this
  rw [hc']
  exact_mod_cast hre

lemma forward (T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ) (hT : EquivPosMaps.TwoPositive.IsPositiveMap T)
    (ρ : Matrix (H × K) (H × K) ℂ) [Nonempty H] [Nonempty K]
    (h : QAlgorithms.Entanglement.IsSeparableDensity ρ) :
    (QAlgorithms.idTensorSuperop (R := H) (⇑T) ρ).PosSemidef := by
  obtain ⟨q, w, A, B, hw, -, hAB, rfl⟩ := h
  rw [← idT_apply, map_sum]
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  rw [map_smul, idT_kron]
  exact ((hAB j).1.1.kronecker (hT _ (hAB j).2.1)).smul (by exact_mod_cast hw j)


lemma isClosed_psd {n : Type*} [Fintype n] : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  have : {A : Matrix n n ℂ | A.PosSemidef} =
      {A | A.IsHermitian} ∩ ⋂ x : n → ℂ, {A | 0 ≤ star x ⬝ᵥ A.mulVec x} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, fun x => h.dotProduct_mulVec_nonneg x⟩,
      fun h => Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h.1 h.2⟩
  rw [this]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · have : {A : Matrix n n ℂ | A.IsHermitian} = {A | Aᴴ = A} := rfl
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_id
  · exact isClosed_le continuous_const (by fun_prop)

lemma entry_bound {n : Type*} [Fintype n] (A : Matrix n n ℂ) (h : A.PosSemidef) (ht : A.trace = 1)
    (i j : n) : ‖A i j‖ ≤ 1 := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h
  have htr : ∑ a : Fin m, ∑ k : n, ‖v a k‖ ^ 2 = 1 := by
    have := congrArg Complex.re ht
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ∀ a (k : n), ‖v a k‖ ^ 2 ≤ ∑ k', ‖v a k'‖ ^ 2 := fun a k =>
    Finset.single_le_sum (f := fun k' => ‖v a k'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  calc ‖(∑ a : Fin m, Matrix.vecMulVec (v a) (star (v a))) i j‖
      = ‖∑ a, v a i * star (v a j)‖ := by simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    _ ≤ ∑ a, ‖v a i * star (v a j)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ((‖v a i‖ ^ 2 + ‖v a j‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖v a i‖ - ‖v a j‖)]
    _ ≤ ∑ a, ((∑ k', ‖v a k'‖ ^ 2 + ∑ k', ‖v a k'‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        linarith [hle a i, hle a j]
    _ = 1 := by
        rw [← htr]
        refine Finset.sum_congr rfl fun a _ => by ring

lemma dens_compact {n : Type*} [Fintype n] :
    IsCompact {A : Matrix n n ℂ | QAlgorithms.IsDensityMatrix A} := by
  have hc : IsCompact (Set.pi Set.univ (fun i : n => Set.pi Set.univ
      (fun j : n => Metric.closedBall (0 : ℂ) 1)) : Set (Matrix n n ℂ)) :=
    isCompact_univ_pi (fun i => isCompact_univ_pi fun j => isCompact_closedBall 0 1)
  refine hc.of_isClosed_subset ?_ ?_
  · have : {A : Matrix n n ℂ | QAlgorithms.IsDensityMatrix A} =
        {A : Matrix n n ℂ | A.PosSemidef} ∩ {A | A.trace = 1} := rfl
    rw [this]
    refine isClosed_psd.inter (isClosed_eq ?_ continuous_const)
    unfold Matrix.trace Matrix.diag
    fun_prop
  · intro A hA i _ j _
    simpa using entry_bound A hA.1 hA.2 i j

lemma P_compact [Nonempty H] [Nonempty K] :
    IsCompact {X : Matrix (H × K) (H × K) ℂ | ∃ A B, QAlgorithms.IsDensityMatrix A ∧
      QAlgorithms.IsDensityMatrix B ∧ X = Matrix.kronecker A B} := by
  have := (dens_compact (n := H)).prod (dens_compact (n := K))
  have h2 := this.image (f := fun p : Matrix H H ℂ × Matrix K K ℂ => Matrix.kronecker p.1 p.2) (by
    unfold Matrix.kronecker Matrix.kroneckerMap
    fun_prop)
  convert h2 using 1
  ext X
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨A, B, ⟨hA, hB⟩, rfl⟩
  · rintro ⟨A, B, ⟨hA, hB⟩, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩


lemma sum_extend_zero {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M] {N : ℕ} (e : α ↪ Fin N) (f : α → M) :
    ∑ j, Function.extend e f 0 j = ∑ a, f a := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact e.injective.extend_apply f 0 a
  · intro j _ hj
    have : ¬ ∃ a, e a = j := by
      rintro ⟨a, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ a))
    rw [Function.extend_apply' _ _ _ this]; rfl

lemma hull_compact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsCompact P) (hne : P.Nonempty) : IsCompact (convexHull ℝ P) := by
  classical
  set N := Module.finrank ℝ E + 1 with hN
  obtain ⟨p0, hp0⟩ := hne
  have hS : IsCompact (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => P)) :=
    (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => hP)
  have hcont : Continuous (fun z : (Fin N → ℝ) × (Fin N → E) => ∑ i, z.1 i • z.2 i) := by
    fun_prop
  have heq : convexHull ℝ P = (fun z : (Fin N → ℝ) × (Fin N → E) => ∑ i, z.1 i • z.2 i) ''
      (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => P)) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨t, htP, hai, hxt⟩ := hx
      obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxt
      have hcard : Fintype.card t ≤ N := (hai.card_le_finrank_succ).trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := t) (β := Fin N)
        (by simpa using hcard)
      refine ⟨(Function.extend e (fun a : t => w a) 0, Function.extend e (fun a : t => (a : E)) (fun _ => p0)), ⟨?_, ?_⟩, ?_⟩
      · dsimp only
        refine ⟨fun j => ?_, ?_⟩
        · by_cases h : ∃ a, e a = j
          · obtain ⟨a, rfl⟩ := h
            rw [e.injective.extend_apply]; exact hw0 _ a.2
          · rw [Function.extend_apply' _ _ _ h]; exact le_refl _
        · rw [sum_extend_zero e (fun a : t => w a)]
          rw [Finset.sum_coe_sort t w]; exact hw1
      · dsimp only
        intro j _
        dsimp only
        by_cases h : ∃ a, e a = j
        · obtain ⟨a, rfl⟩ := h
          rw [e.injective.extend_apply]; exact htP a.2
        · rw [Function.extend_apply' _ _ _ h]; exact hp0
      · dsimp only
        have : ∀ j, Function.extend e (fun a : t => w a) 0 j • Function.extend e (fun a : t => (a : E)) (fun _ => p0) j
            = Function.extend e (fun a : t => w a • (a : E)) 0 j := by
          intro j
          by_cases h : ∃ a, e a = j
          · obtain ⟨a, rfl⟩ := h
            simp only [e.injective.extend_apply]
          · simp only [Function.extend_apply' _ _ _ h]; simp
        simp only [this]
        rw [sum_extend_zero e (fun a : t => w a • (a : E))]
        rw [Finset.sum_coe_sort t (fun y => w y • y)]; exact hwx
    · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact (convex_convexHull ℝ P).sum_mem (fun i _ => hz1.1 i) hz1.2
        (fun i _ => subset_convexHull ℝ P (hz2 i (Set.mem_univ i)))
  rw [heq]
  exact hS.image hcont

def PSet (H K : Type*) [Fintype H] [Fintype K] : Set (Matrix (H × K) (H × K) ℂ) :=
  {X | ∃ A B, QAlgorithms.IsDensityMatrix A ∧ QAlgorithms.IsDensityMatrix B ∧ X = Matrix.kronecker A B}

lemma sep_iff_hull [Nonempty H] [Nonempty K] (X : Matrix (H × K) (H × K) ℂ) :
    QAlgorithms.Entanglement.IsSeparableDensity X ↔ X ∈ convexHull ℝ (PSet H K) := by
  constructor
  · rintro ⟨q, w, A, B, hw, hw1, hAB, rfl⟩
    have := (convex_convexHull ℝ (PSet H K)).sum_mem (t := Finset.univ) (w := w)
      (z := fun j => Matrix.kronecker (A j) (B j)) (fun j _ => hw j) hw1
      (fun j _ => subset_convexHull ℝ _ ⟨A j, B j, (hAB j).1, (hAB j).2, rfl⟩)
    convert this using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.coe_smul (w j) _).symm
  · intro hX
    obtain ⟨ι, _, z, w, hz, -, hw0, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hX
    classical
    let e := Fintype.equivFin ι
    choose A B hA hB hzAB using fun i => hz (Set.mem_range_self i)
    refine ⟨Fintype.card ι, fun j => w (e.symm j), fun j => A (e.symm j), fun j => B (e.symm j),
      fun j => (hw0 _).le, ?_, fun j => ⟨hA _, hB _⟩, ?_⟩
    · rw [Equiv.sum_comp e.symm w]; exact hw1
    · rw [← hwx]
      rw [← Equiv.sum_comp e.symm (fun i => w i • z i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.coe_smul, hzAB]

lemma dens_single {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    QAlgorithms.IsDensityMatrix (Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ)))) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace_vecMulVec]
  simp [dotProduct, Pi.single_apply]

instance instLCS {n m : Type*} [Fintype n] [Fintype m] : LocallyConvexSpace ℝ (Matrix n m ℂ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (n → m → ℂ))

lemma PSet_nonempty [Nonempty H] [Nonempty K] : (PSet H K).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty H›
  obtain ⟨k⟩ := ‹Nonempty K›
  exact ⟨_, _, _, dens_single i, dens_single k, rfl⟩

lemma hahn (ρ : Matrix (H × K) (H × K) ℂ) [Nonempty H] [Nonempty K]
    (hns : ¬ QAlgorithms.Entanglement.IsSeparableDensity ρ) :
    ∃ (f : Matrix (H × K) (H × K) ℂ →L[ℝ] ℝ) (u : ℝ), f ρ < u ∧
      ∀ A B, QAlgorithms.IsDensityMatrix A → QAlgorithms.IsDensityMatrix B →
        u < f (Matrix.kronecker A B) := by
  have hcl : IsClosed (convexHull ℝ (PSet H K)) :=
    (hull_compact P_compact PSet_nonempty).isClosed
  rw [sep_iff_hull] at hns
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hns
  exact ⟨f, u, h1, fun A B hA hB => h2 _ (subset_convexHull ℝ _ ⟨A, B, hA, hB, rfl⟩)⟩

lemma f_cs {n : Type*} [Fintype n] (f : Matrix n n ℂ →L[ℝ] ℝ) (z : ℂ) (M : Matrix n n ℂ) :
    f (z • M) = z.re * f M + z.im * f (Complex.I • M) := by
  have : z • M = z.re • M + z.im • (Complex.I • M) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  rw [this, map_add, map_smul, map_smul]; rfl

lemma rep {n : Type*} [Fintype n] [DecidableEq n] (f : Matrix n n ℂ →L[ℝ] ℝ) :
    ∃ W0 : Matrix n n ℂ, ∀ X, f X = ((W0 * X).trace).re := by
  refine ⟨Matrix.of fun q p => ((f (Matrix.single p q 1) : ℝ) : ℂ) -
    Complex.I * ((f (Complex.I • Matrix.single p q 1) : ℝ) : ℂ), fun X => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have : Matrix.single q p (X q p) = X q p • Matrix.single q p (1 : ℂ) := by
    rw [Matrix.smul_single]; simp
  rw [this, f_cs]
  simp
  ring

lemma herm_trace {n : Type*} [Fintype n] (W0 X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (((1 / 2 : ℂ) • (W0 + W0ᴴ)) * X).trace = (((W0 * X).trace.re : ℝ) : ℂ) := by
  have h1 : (W0ᴴ * X).trace = star (W0 * X).trace := by
    have : W0ᴴ * X = (X * W0)ᴴ := by
      rw [Matrix.conjTranspose_mul, hX.eq]
    rw [this, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, h1]
  have := Complex.add_conj (W0 * X).trace
  simp only [Complex.star_def, smul_eq_mul]
  rw [this]; push_cast; ring

lemma witness [Nonempty H] [Nonempty K] (ρ : Matrix (H × K) (H × K) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hns : ¬ QAlgorithms.Entanglement.IsSeparableDensity ρ) :
    ∃ W : Matrix (H × K) (H × K) ℂ, W.IsHermitian ∧
      (∀ A : Matrix H H ℂ, ∀ B : Matrix K K ℂ, QAlgorithms.IsDensityMatrix A →
        QAlgorithms.IsDensityMatrix B → 0 ≤ ((W * Matrix.kronecker A B).trace).re) ∧
      ((W * ρ).trace).re < 0 := by
  obtain ⟨f, u, h1, h2⟩ := hahn ρ hns
  obtain ⟨W0, hW0⟩ := rep f
  refine ⟨((1 / 2 : ℂ) • (W0 + W0ᴴ)) - (u : ℂ) • 1, ?_, ?_, ?_⟩
  · refine Matrix.IsHermitian.sub ?_ ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, add_comm]
      ring
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply, Matrix.one_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.one_apply, hij, Ne.symm hij]
  · intro A B hA hB
    have hX : (Matrix.kronecker A B).IsHermitian := (hA.1.kronecker hB.1).isHermitian
    have htr : (Matrix.kronecker A B).trace = 1 := by
      have e : (Matrix.kronecker A B).trace = A.trace * B.trace := Matrix.trace_kronecker A B
      rw [e, hA.2, hB.2]; simp
    rw [Matrix.sub_mul, Matrix.trace_sub, herm_trace _ _ hX, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, htr]
    have := h2 A B hA hB
    rw [hW0] at this
    simp only [Complex.sub_re, Complex.ofReal_re, smul_eq_mul, mul_one, Complex.ofReal_re,
      Complex.re_ofReal_mul] 
    linarith
  · rw [Matrix.sub_mul, Matrix.trace_sub, herm_trace _ _ hρ.1.isHermitian, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, hρ.2]
    have := h1
    rw [hW0] at this
    simp only [Complex.sub_re, Complex.ofReal_re, smul_eq_mul, mul_one]
    linarith

theorem main (ρ : Matrix (H × K) (H × K) ℂ) [Nonempty H] [Nonempty K]
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.Entanglement.IsSeparableDensity ρ ↔
      ∀ T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ, EquivPosMaps.TwoPositive.IsPositiveMap T →
        (QAlgorithms.idTensorSuperop (R := H) (⇑T) ρ).PosSemidef := by
  constructor
  · intro h T hT; exact forward T hT ρ h
  · intro h
    by_contra hns
    obtain ⟨W, hW, hb, hneg⟩ := witness ρ hρ hns
    have hpos := h (Tmap W) (Tmap_pos W hW (blockpos W hW hb))
    have h0 := hpos.dotProduct_mulVec_nonneg (fun p : H × H => if p.1 = p.2 then (1 : ℂ) else 0)
    rw [← idT_apply, omega_eq] at h0
    have := (Complex.nonneg_iff.1 h0).1
    linarith
end KQ

theorem solution {H K : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.Entanglement.IsSeparableDensity ρ ↔
      ∀ T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ, EquivPosMaps.TwoPositive.IsPositiveMap T →
        (QAlgorithms.idTensorSuperop (R := H) (⇑T) ρ).PosSemidef :=
  KQ.main ρ hρ
