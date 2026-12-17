-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P29.canonical_sector_weights
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T11:43:25.893701+00:00
-- url     : https://prove2.me/submissions/241773e2-a8bb-46e5-a40d-92e669e4b326

import Definitions.hex_b9.hex_53.Def_QAlgorithms_Papers_Independent_Next46_P29
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {d e : ℕ}
lemma scalar (U : BasedUnitaryRep G d) (hi : IsIrreducible (asProjectiveRep U))
    (A : Matrix (Fin d) (Fin d) ℂ) (ha : ∀ g, repMatrix U g * A = A * repMatrix U g) :
    ∃ z : ℂ, A = z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have : Nonempty (Fin d) := ⟨⟨0,hi.1⟩⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have hv := hi.2 (Module.End.eigenspace (Matrix.toLin' A) z) (by
    intro g v h
    rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply] at h ⊢
    change A *ᵥ (repMatrix U g *ᵥ v) = z • (repMatrix U g *ᵥ v)
    rw [Matrix.mulVec_mulVec,← ha,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul])
  refine ⟨z,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have ht : v ∈ Module.End.eigenspace (Matrix.toLin' A) z := by
    rw [hv.resolve_left hz]; trivial
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp ht

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
def avg (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (A : Matrix (Fin d) (Fin e) ℂ) := ∫ g, repMatrix U g * A * (repMatrix V g)ᴴ ∂mu

lemma intg (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (A : Matrix (Fin d) (Fin e) ℂ) :
    Integrable (fun g => repMatrix U g * A * (repMatrix V g)ᴴ) mu := by
  exact ((U.continuous_matrix.matrix_mul continuous_const).matrix_mul
    V.continuous_matrix.matrix_conjTranspose).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mult (U : BasedUnitaryRep G d) (g h : G) :
    repMatrix U (g*h) = repMatrix U g * repMatrix U h := by
  unfold repMatrix; rw [map_mul]; rfl
lemma intertwine (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (A : Matrix (Fin d) (Fin e) ℂ) (g : G) :
    repMatrix U g * avg mu U V A = avg mu U V A * repMatrix V g := by
  let L : Matrix (Fin d) (Fin e) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin e) ℂ :=
    { toFun := fun Y => repMatrix U g * Y * (repMatrix V g)ᴴ
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have eq : repMatrix U g * avg mu U V A * (repMatrix V g)ᴴ = avg mu U V A := by
    change L.toContinuousLinearMap (avg mu U V A) = _
    unfold avg
    rw [← L.toContinuousLinearMap.integral_comp_comm (intg mu U V A)]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=mu) (fun h => repMatrix U h * A * (repMatrix V h)ᴴ) g)
    apply integral_congr_ae
    filter_upwards with h
    change repMatrix U g * (repMatrix U h * A * (repMatrix V h)ᴴ) * (repMatrix V g)ᴴ = _
    simp only [mult,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have ht := congrArg (fun Y => Y * repMatrix V g) eq
  simpa only [Matrix.mul_assoc,show (repMatrix V g)ᴴ * repMatrix V g = 1 from (V.hom g).property.1,
    Matrix.mul_one] using ht
lemma diag (U : BasedUnitaryRep G d) (hi : IsIrreducible (asProjectiveRep U))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    avg mu U U A = (A.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨z,hz⟩ := scalar U hi _ (intertwine mu U U A)
  have h : (avg mu U U A).trace = A.trace := by
    let L := (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap
    change L (avg mu U U A) = _
    unfold avg
    rw [← L.integral_comp_comm (intg mu U U A)]
    have eq (g : G) : L (repMatrix U g * A * (repMatrix U g)ᴴ) = A.trace := by
      change Matrix.trace (repMatrix U g * A * (repMatrix U g)ᴴ) = A.trace
      rw [Matrix.trace_mul_cycle,show (repMatrix U g)ᴴ * repMatrix U g = 1 from (U.hom g).property.1,Matrix.one_mul]
    simp_rw [eq]
    simp
  rw [hz,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at h
  rw [hz,← (eq_div_iff (show (d:ℂ) ≠ 0 by exact_mod_cast hi.1.ne')).mpr h]

lemma entry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {f : G → Matrix ι κ ℂ}
    (hf : Integrable f mu) (i : ι) (j : κ) :
    (∫ g, f g ∂mu) i j = ∫ g, f g i j ∂mu :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm hf).symm
lemma coeff (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (i j : Fin d) (k l : Fin e) :
    (∫ g, repMatrix U g i j * conj (repMatrix V g k l) ∂mu) =
    avg mu U V (Matrix.single j l 1) i k := by
  rw [avg,entry mu (intg mu U V _)]
  apply integral_congr_ae
  filter_upwards with g
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

lemma row (C : CanonicalToken G) (q : Fin C.count) (i j : Fin (C.dim q)) (g : G) :
    tokenOrbit C g ⟨q,i,j⟩ =
      (Real.sqrt ((C.dim q : ℝ) / tokenDimension C) : ℂ) * repMatrix (C.rep q) g i j := by
  classical
  change ((tokenLeft C g) *ᵥ (canonicalKet C)) ⟨q,i,j⟩ = _
  rw [tokenLeft,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_eq_single q]
  · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
    simp [canonicalKet,mul_comm]
  · intro b _ hb
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Ne.symm hb]
  · simp

lemma token (C : CanonicalToken G) (a b : TokenIndex C) :
    (∫ g, tokenOrbit C g a * conj (tokenOrbit C g b) ∂mu) =
    ((tokenDimension C : ℂ)⁻¹ • (1 : Matrix (TokenIndex C) (TokenIndex C) ℂ)) a b := by
  classical
  obtain ⟨q,i,j⟩ := a
  obtain ⟨p,k,l⟩ := b
  let w (u : Fin C.count) : ℂ := Real.sqrt ((C.dim u : ℝ) / tokenDimension C)
  have eq (g : G) : tokenOrbit C g ⟨q,i,j⟩ * conj (tokenOrbit C g ⟨p,k,l⟩) =
      (w q*w p) * (repMatrix (C.rep q) g i j * conj (repMatrix (C.rep p) g k l)) := by
    rw [row,row,map_mul,Complex.conj_ofReal]
    unfold w; ring
  simp_rw [eq]
  rw [integral_const_mul,coeff]
  by_cases h : q = p
  · subst p
    rw [diag mu _ (C.irreducible q)]
    have tr : (Matrix.single j l (1 : ℂ)).trace = if j = l then 1 else 0 := by
      simp [Matrix.trace,Matrix.diag,Matrix.single_apply,ite_and,eq_comm]
    have hw : w q * w q = (C.dim q : ℂ) / tokenDimension C := by
      unfold w
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    rw [hw,tr]
    have hd : (C.dim q : ℂ) ≠ 0 := by exact_mod_cast (C.dim_pos q).ne'
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [Matrix.one_apply,hi,hj,hd] <;> field_simp
  · rw [C.inequivalent q p h _ (intertwine mu _ _ _)]
    simp [Matrix.one_apply,h]
lemma mixed_block (C : CanonicalToken G) (U : BasedUnitaryRep G d) (g : G)
    (a b : TokenIndex C × Fin d) :
    (orbitKraus C U g * (mixed (O:=Fin d) : Matrix (Fin d) (Fin d) ℂ) * (orbitKraus C U g)ᴴ) a b =
      (tokenOrbit C g a.1 * conj (tokenOrbit C g b.1)) * (mixed (O:=Fin d) : Matrix (Fin d) (Fin d) ℂ) a.2 b.2 := by
  have he : repMatrix U g * (repMatrix U g)ᴴ = 1 := (U.hom g).property.2
  have hx := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a.2 b.2) he
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at hx
  rw [mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.smul_apply,← hx]
  simp only [orbitKraus,Matrix.conjTranspose_apply,star_mul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [starRingEnd_apply]
  ring

lemma cont (C : CanonicalToken G) (U : BasedUnitaryRep G d) :
    Continuous (orbitKraus C U) := by
  apply continuous_matrix
  rintro ⟨⟨q,i,j⟩,x⟩ y
  simp only [orbitKraus,row]
  have h (k : ℕ) (V : BasedUnitaryRep G k) (s t : Fin k) :
      Continuous fun g => repMatrix V g s t :=
    ((Matrix.entryLinearMap ℂ ℂ s t).continuous_of_finiteDimensional).comp V.continuous_matrix
  exact (continuous_const.mul (h _ _ _ _)).mul (h _ _ _ _)
end TokenProof
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable (C : CanonicalToken G) (U : BasedUnitaryRep G s)
def Z (t : G) := (tokenLeft C t).kronecker (repMatrix U t)
lemma left_orbit (t g : G) (a : TokenIndex C) :
    ((tokenLeft C t) *ᵥ tokenOrbit C g) a = tokenOrbit C (t*g) a := by
  classical
  obtain ⟨q,i,j⟩ := a
  rw [tokenLeft,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_eq_single q]
  · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
    simp only [row,mult,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  · intro b _ hb
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Ne.symm hb]
  · simp
lemma shift (t g : G) :
    Z C U t * orbitKraus C U g = orbitKraus C U (t*g) := by
  ext ⟨a,i⟩ j
  simp only [Z,orbitKraus,Matrix.mul_apply,Matrix.kronecker, Matrix.kroneckerMap_apply,Fintype.sum_prod_type]
  rw [← left_orbit,mult,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
def overlap (t g : G) := ∑ a, conj (tokenOrbit C g a) * tokenOrbit C (t*g) a
lemma overlap_eq (t g : G) : overlap C t g =
    ∑ q, (Real.sqrt ((C.dim q : ℝ) / tokenDimension C) : ℂ)^2 * (repMatrix (C.rep q) t).trace := by
  unfold overlap
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  let V := C.rep q
  have e : repMatrix V g * (repMatrix V g)ᴴ = 1 := (V.hom g).property.2
  rw [Fintype.sum_prod_type, Matrix.trace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (repMatrix V (t*g) * (repMatrix V g)ᴴ) i i = repMatrix V t i i := by
    rw [mult,Matrix.mul_assoc,e,Matrix.mul_one]
  change _ = _ * repMatrix V t i i
  rw [← hi,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row,map_mul,Complex.conj_ofReal,Matrix.conjTranspose_apply,V]
  simp only [starRingEnd_apply]
  ring
def lin {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun Y => (X * Y).trace
    map_add' := by intros; rw [Matrix.mul_add,Matrix.trace_add]
    map_smul' := by intros; simp }
lemma test (hi : IsIrreducible (asProjectiveRep U)) (t : G)
    (rho : Matrix (Fin s) (Fin s) ℂ) (hr : rho.trace = 1) :
    (Z C U t * canonicalEncoding mu C U rho).trace =
      overlap C t 1 * (repMatrix U t * ((1/(s:ℂ)) • (1 : Matrix (Fin s) (Fin s) ℂ))).trace := by
  have h := cont C U
  have hf : Integrable (fun g => orbitKraus C U g * rho * (orbitKraus C U g)ᴴ) mu :=
    ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (lin (Z C U t)).toContinuousLinearMap (canonicalEncoding mu C U rho) =
    _ * (lin (repMatrix U t)).toContinuousLinearMap _
  rw [canonicalEncoding,← (lin _).toContinuousLinearMap.integral_comp_comm hf,← hr,← diag mu U hi rho,
    avg,← (lin _).toContinuousLinearMap.integral_comp_comm (intg mu U U rho),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  change (Z C U t * (orbitKraus C U g * rho * (orbitKraus C U g)ᴴ)).trace =
    overlap C t 1 * (repMatrix U t * (repMatrix U g * rho * (repMatrix U g)ᴴ)).trace
  have eq : (orbitKraus C U g)ᴴ * orbitKraus C U (t*g) =
      overlap C t g • ((repMatrix U g)ᴴ * repMatrix U (t*g)) := by
    ext i j
    simp only [orbitKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Matrix.smul_apply,smul_eq_mul,overlap,star_mul,starRingEnd_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,shift,Matrix.trace_mul_cycle,eq,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,mult,← Matrix.mul_assoc (repMatrix U t),
    Matrix.trace_mul_cycle (repMatrix U t),overlap_eq,overlap_eq]
  simp only [Matrix.mul_assoc]

variable {C U} (J : JointDecomposition C U)
def W (p : Fin J.count) (t : G) :=
  (repMatrix (J.rep p) t).kronecker (1 : Matrix (Fin (J.mult p)) (Fin (J.mult p)) ℂ)
def chi (q : Fin J.count) (t : G) := conj (repMatrix (J.rep q) t).trace
lemma cc {d : ℕ} (V : BasedUnitaryRep G d) (i j : Fin d) :
    Continuous fun g => repMatrix V g i j :=
  ((Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional).comp V.continuous_matrix
lemma cw (p : Fin J.count) : Continuous (W J p) := by
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact (cc _ i j).mul continuous_const
lemma cchi (q : Fin J.count) : Continuous (chi J q) := by
  unfold chi Matrix.trace
  exact (continuous_finsetSum _ fun i _ => cc (J.rep q) i i).star
lemma char_entry (q p : Fin J.count) (i j : Fin (J.dim p)) :
    (∫ t, chi J q t * repMatrix (J.rep p) t i j ∂mu) =
      if p=q then (J.dim p : ℂ)⁻¹ * (1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ) i j else 0 := by
  have h (t : G) : chi J q t * repMatrix (J.rep p) t i j =
      ∑ l, repMatrix (J.rep p) t i j * conj (repMatrix (J.rep q) t l l) := by
    rw [mul_comm,chi,Matrix.trace,map_sum,Finset.mul_sum]; rfl
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [coeff mu]
    by_cases hp : p=q
    · subst p
      simp only [if_true,diag mu _ (J.irreducible q)]
      have tr (l : Fin (J.dim q)) : (Matrix.single j l (1 : ℂ)).trace = if j=l then 1 else 0 := by
        simp [Matrix.trace,Matrix.diag,Matrix.single_apply,ite_and,eq_comm]
      simp [tr,Matrix.one_apply,ite_div,ite_mul,eq_comm]
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun l _ => congrArg (fun X => X i l)
        (J.inequivalent p q hp _ (intertwine mu _ _ (Matrix.single j l 1)))
  · intro l _
    exact ((cc (J.rep p) i j).mul (cc (J.rep q) l l).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
lemma char_block (q p : Fin J.count) :
    (∫ t, chi J q t • W J p t ∂mu) =
      if p=q then (J.dim p : ℂ)⁻¹ • (1 : Matrix (Fin (J.dim p) × Fin (J.mult p)) _ ℂ) else 0 := by
  have hint : Integrable (fun t => chi J q t • W J p t) mu := ((cchi J q).smul (cw J p)).integrable_of_hasCompactSupport (μ:=mu)
    (HasCompactSupport.of_compactSpace _)
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [entry mu hint]
  simp only [Matrix.smul_apply,smul_eq_mul,W,Matrix.kronecker,Matrix.kroneckerMap_apply,← mul_assoc]
  rw [integral_mul_const,char_entry]
  split <;> simp [Matrix.one_apply,ite_and]
  by_cases h : a = b <;> simp [h]
def obs {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) (Y : Matrix ι ι ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun X => (B * X * Bᴴ * Y).trace
    map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intros; simp }
lemma detect (q : Fin J.count) (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    (∫ t, chi J q t * (Z C U t * Y).trace ∂mu) =
      (J.dim q : ℂ)⁻¹ * (sectorBlock J q Y).trace := by
  let L := fun p => (obs (J.basis p) Y).toContinuousLinearMap
  have f (t : G) : chi J q t * (Z C U t * Y).trace =
      ∑ p, L p (chi J q t • W J p t) := by
    have e : Z C U t = ∑ p, J.basis p * W J p t * (J.basis p)ᴴ := by
      calc
        _ = Z C U t * ∑ p, J.basis p * (J.basis p)ᴴ := by rw [J.exhaustive,Matrix.mul_one]
        _ = _ := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Matrix.mul_assoc,Z,J.intertwines]; rfl
    rw [e,Matrix.sum_mul,Matrix.trace_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]; rfl
  have h (p) : Integrable (fun t => chi J q t • W J p t) mu := ((cchi J q).smul (cw J p)).integrable_of_hasCompactSupport (μ:=mu)
    (HasCompactSupport.of_compactSpace _)
  simp_rw [f]
  rw [integral_finsetSum Finset.univ (fun p _ => (L p).integrable_comp (h p))]
  simp_rw [fun p => (L p).integral_comp_comm (h p),char_block mu J q]
  rw [Finset.sum_eq_single q]
  · rw [if_pos rfl,map_smul]
    change (J.dim q : ℂ)⁻¹ * (J.basis q * (1 : Matrix (Fin (J.dim q) × Fin (J.mult q)) (Fin (J.dim q) × Fin (J.mult q)) ℂ) * (J.basis q)ᴴ * Y).trace = _
    rw [Matrix.mul_one,Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    unfold sectorBlock
    simp only [Matrix.trace,Matrix.diag,traceLeft,Matrix.of_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  · intro b _ hb; rw [if_neg hb,map_zero]
  · simp

end TokenProof
end

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator

open QAlgorithms
open QAlgorithms.Papers.Independent.Next46.P29

open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)

open QAlgorithms.Papers.Independent.Information100.P63 (mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)

open QAlgorithms.Papers.Independent.Information100.P71 (IsSubchannel)

attribute [local instance] Classical.decEq Classical.propDecidable

section GeneralResults

variable {G : Type*} [Group G] [TopologicalSpace G] [hTop : IsTopologicalGroup G]
  [hCompact : CompactSpace G] [hT2 : T2Space G] [MeasurableSpace G] [hBorel : BorelSpace G]
  (mu : Measure G) [hHaar : Measure.IsHaarMeasure mu] [hProb : IsProbabilityMeasure mu]

include hTop hCompact hT2 hBorel hHaar hProb

theorem mixed_preserves (hLie : HasLieStructure G)
    (C : CanonicalToken G) {s : ℕ} (hs : 0 < s) (U : BasedUnitaryRep G s) :
    canonicalEncoding mu C U (mixed (O := Fin s)) =
      ((tokenDimension C : ℂ)⁻¹ • (1 : Matrix (TokenIndex C) (TokenIndex C) ℂ)).kronecker
        (mixed (O := Fin s)) := by
  have h := TokenProof.cont C U
  have hi : Integrable (fun g => orbitKraus C U g * (mixed (O:=Fin s) : Matrix (Fin s) (Fin s) ℂ) * (orbitKraus C U g)ᴴ) mu :=
    ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext a b : 1
  rw [canonicalEncoding,TokenProof.entry mu hi]
  simp_rw [TokenProof.mixed_block]
  rw [integral_mul_const,TokenProof.token]
  rfl

theorem solution (hLie : HasLieStructure G)
    (C : CanonicalToken G) {s : ℕ} (hs : 0 < s) (U : BasedUnitaryRep G s)
    (hIrrep : IsIrreducible (asProjectiveRep U)) (J : JointDecomposition C U) :
    ∀ rho, IsDensityMatrix rho → ∀ q : Fin J.count,
      (sectorBlock J q (canonicalEncoding mu C U rho)).trace =
        ((J.dim q * J.mult q : ℕ) : ℂ) / ((tokenDimension C : ℂ) * (s : ℂ)) := by
  intro rho hr q
  let Iₛ : Matrix (Fin s) (Fin s) ℂ := mixed (O:=Fin s)
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have tr : Iₛ.trace = 1 := by
    simp [Iₛ,mixed,Matrix.trace_smul,sn]
  have eq : (sectorBlock J q (canonicalEncoding mu C U rho)).trace =
      (sectorBlock J q (canonicalEncoding mu C U Iₛ)).trace := by
    apply mul_left_cancel₀ (inv_ne_zero (show (J.dim q:ℂ) ≠ 0 by exact_mod_cast (J.dim_pos q).ne'))
    rw [← TokenProof.detect mu J,← TokenProof.detect mu J]
    apply integral_congr_ae
    filter_upwards with t
    rw [TokenProof.test mu C U hIrrep t rho hr.2,TokenProof.test mu C U hIrrep t Iₛ tr]
  rw [eq]
  unfold Iₛ
  rw [mixed_preserves mu hLie C hs U,mixed,Fintype.card_fin,Matrix.kronecker,Matrix.smul_kronecker,
    Matrix.kronecker_smul,Matrix.one_kronecker_one,sectorBlock,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,J.orthonormal]
  have ht {d m : ℕ} (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) : (traceLeft X).trace = X.trace := by
    simp only [Matrix.trace,Matrix.diag,traceLeft,Matrix.of_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [ht,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,mul_inv]
  ring
end GeneralResults
end
