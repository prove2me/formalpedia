-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.square_root_measurement
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T17:49:26.645106+00:00
-- url     : https://prove2.me/submissions/78bf0bf6-3515-40a5-ab82-efb9bac06109

import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]

namespace OrbitProof
open scoped InnerProductSpace
open Matrix
variable {R : FiniteModel G I S}
abbrev H (A : Type*) := EuclideanSpace ℂ A
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
lemma app (M : Matrix A B ℂ) (N : Matrix B C ℂ) (x : H C) :
    toEuclideanLin (M*N) x = toEuclideanLin M (toEuclideanLin N x) := by
  simp only [toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec_mulVec]
lemma ident (x : H A) : toEuclideanLin (1 : Matrix A A ℂ) x = x := by
  simp [toEuclideanLin_apply]
def inc (A : Type*) [DecidableEq A] (v : H B) : Matrix (A × B) A ℂ :=
  Matrix.of fun p i => if p.1 = i then v p.2 else 0
lemma inc_act (v : H B) (w : H A) :
    toEuclideanLin (inc A v) w = tensorVec w v := by
  ext ⟨i,j⟩
  simp [toEuclideanLin_apply,mulVec,dotProduct,inc,tensorVec,ite_mul,mul_comm]
lemma inc_pair (v w : H B) :
    (inc A v)ᴴ * inc A w = ⟪v,w⟫_ℂ • (1 : Matrix A A ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [inc,mul_apply,Fintype.sum_prod_type,ite_mul,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,mul_comm]
  · simp [inc,mul_apply,Fintype.sum_prod_type,ite_mul,one_apply,h,Ne.symm h]
lemma inc_proj (v : H B) :
    inc A v * (inc A v)ᴴ = (1 : Matrix A A ℂ).kronecker (pureDensity v) := by
  ext ⟨i,j⟩ ⟨l,m⟩
  by_cases h : i=l <;> simp [inc,mul_apply,ite_mul,one_apply,kroneckerMap_apply,pureDensity,h,eq_comm]
lemma inc_rep (v : H B) (M : Matrix A A ℂ) :
    (M.kronecker (1 : Matrix B B ℂ)) * inc A v = inc A v * M := by
  ext ⟨i,j⟩ l
  simp [inc,mul_apply,ite_mul,mul_ite,Fintype.sum_prod_type,one_apply,kroneckerMap_apply,mul_comm]

variable (D : SchmidtInput R)
abbrev U (R : FiniteModel G I S) (g : G) := (R.U g : Matrix I I ℂ)
abbrev V (R : FiniteModel G I S) (s : S) (g : G) := (R.rep s g : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ)
def J (s : S) (t : Fin (D.r s)) := R.embed s * inc (Fin (R.d s)) (D.right s t)
def wt (s : S) (t : Fin (D.r s)) := D.c s * (Real.sqrt (D.lam s t) : ℂ)
lemma nz (s : S) (t : Fin (D.r s)) : wt D s t ≠ 0 := by
  have hc : D.c s ≠ 0 := fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) ((D.absent s).mpr h)
  exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (D.lam_pos s t)).ne')
lemma jt (s : S) (t : Fin (D.r s)) (g : G) :
    U R g * J D s t = J D s t * V R s g := by
  unfold J U V
  rw [← Matrix.mul_assoc,R.intertwines,Matrix.mul_assoc,inc_rep,Matrix.mul_assoc]
lemma iso (s : S) (t u : Fin (D.r s)) :
    (J D s t)ᴴ * J D s u = (if t=u then (1:ℂ) else 0) • 1 := by
  unfold J
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
    R.embed_isometry,Matrix.one_mul,inc_pair,orthonormal_iff_ite.mp (D.right_orthonormal s)]
lemma different {s b : S} (h : s ≠ b) (t : Fin (D.r s)) (u : Fin (D.r b)) :
    (J D s t)ᴴ * J D b u = 0 := by
  unfold J
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
    R.embed_orthogonal s b h,Matrix.zero_mul,Matrix.mul_zero]
lemma vec :
    D.vector = ∑ s, ∑ t, wt D s t • toEuclideanLin (J D s t) (D.left s t) := by
  unfold SchmidtInput.vector
  refine Finset.sum_congr rfl fun s _ => ?_
  change D.c s • toEuclideanLin (R.embed s) (D.block s) = _
  simp only [SchmidtInput.block,map_sum,map_smul,Finset.smul_sum,smul_smul,J,app,inc_act,wt]
lemma proj :
    D.projector = ∑ s, ∑ t, J D s t * (J D s t)ᴴ := by
  unfold SchmidtInput.projector
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ).kronecker (∑ t, pureDensity (D.right s t)) =
      ∑ t, (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ).kronecker (pureDensity (D.right s t)) := by
    ext; simp [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [e,Matrix.mul_sum]
  erw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [J,conjTranspose_mul,← inc_proj,Matrix.mul_assoc]

lemma dual (s : S) (t : Fin (D.r s)) (g : G) :
    V R s g * (J D s t)ᴴ = (J D s t)ᴴ * U R g := by
  have h := congrArg Matrix.conjTranspose (jt D s t g)
  simp only [conjTranspose_mul] at h
  have e : (U R g)ᴴ * U R g = 1 := (R.U g).property.1
  have f : V R s g * (V R s g)ᴴ = 1 := (R.rep s g).property.2
  calc
    _ = V R s g * ((J D s t)ᴴ * (U R g)ᴴ) * U R g := by simp only [Matrix.mul_assoc,e,Matrix.mul_one]
    _ = _ := by rw [h,← Matrix.mul_assoc,f,Matrix.one_mul]
lemma scalar (R : FiniteModel G I S) (s : S)
    (M : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ) (ha : ∀ g, V R s g * M = M * V R s g) :
    ∃ z : ℂ, M = z • 1 := by
  have : Nonempty (Fin (R.d s)) := ⟨⟨0,R.d_pos s⟩⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  have hv := R.irreducible s (Module.End.eigenspace (Matrix.toLin' M) z) (by
    intro g v h
    rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply] at h ⊢
    change M *ᵥ (V R s g *ᵥ v) = z • (V R s g *ᵥ v)
    rw [Matrix.mulVec_mulVec,← ha,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul])
  refine ⟨z,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have ht : v ∈ Module.End.eigenspace (Matrix.toLin' M) z := by
    rw [hv.resolve_left hz]; trivial
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp ht

lemma diag (X : Matrix I I ℂ) (hc : ∀ g, U R g * X = X * U R g)
    (hx : toEuclideanLin X D.vector = D.vector) (s : S) (t : Fin (D.r s)) :
    (J D s t)ᴴ * X * J D s t = 1 := by
  have inter (b : S) (u : Fin (D.r b)) (g : G) :
      V R s g * ((J D s t)ᴴ * X * J D b u) = (J D s t)ᴴ * X * J D b u * V R b g := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dual,Matrix.mul_assoc _ (U R g),hc]
    simp only [Matrix.mul_assoc,jt]
  obtain ⟨z,hz⟩ := scalar R s _ (inter s t)
  let test := fun (M : Matrix I I ℂ) =>
    ⟪D.left s t,toEuclideanLin ((J D s t)ᴴ * M) D.vector⟫_ℂ
  have aux (M : Matrix I I ℂ) (c : ℂ)
      (comm : ∀ b u g, V R s g * ((J D s t)ᴴ * M * J D b u) =
        (J D s t)ᴴ * M * J D b u * V R b g)
      (e : (J D s t)ᴴ * M * J D s t = c • 1) : test M = wt D s t * c := by
    unfold test
    rw [vec]
    simp only [map_sum,map_smul,inner_sum,inner_smul_right,← app]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single t]
      · simp [e,ident,(D.left_orthonormal s).1 t]
      · intro u _ hu
        obtain ⟨w,hw⟩ := scalar R s _ (comm s u)
        simp [hw,ident,orthonormal_iff_ite.mp (D.left_orthonormal s),Ne.symm hu]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun u _ => by
        rw [R.inequivalent s b (Ne.symm hb) _ (comm b u)]
        simp
    · simp
  have h1 : test 1 = wt D s t * 1 := by
    refine aux _ _ ?_ ?_
    · intro b u g
      rw [Matrix.mul_one,← Matrix.mul_assoc,dual]
      simp only [Matrix.mul_assoc,jt]
    · simp [iso]
  have e : test X = test 1 := by unfold test; rw [app,hx,app,ident]
  rw [aux X z inter hz,h1] at e
  rw [hz,mul_left_cancel₀ (nz D s t) e,one_smul]

abbrev K := cyclicSpan (R := R) D.vector
lemma gen (g : G) : toEuclideanLin (U R g) D.vector ∈ K D :=
  Submodule.subset_span (Set.mem_range_self g)
lemma inv (g : G) (x : H I) (hx : x ∈ K D) : toEuclideanLin (U R g) x ∈ K D := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    have z := gen D (g*a)
    have hn : R.phase g a ≠ 0 := norm_ne_zero_iff.mp (by rw [R.phase_norm]; norm_num)
    have zz := (K D).smul_mem (R.phase g a)⁻¹ z
    rw [show U R (g*a) = R.phase g a • (U R g * U R a) from R.mul_phase g a,
      map_smul,LinearMap.smul_apply,inv_smul_smul₀ hn,app] at zz
    exact zz
  | zero => simp
  | add x y _ _ h k => rw [map_add]; exact (K D).add_mem h k
  | smul a x _ h => rw [map_smul]; exact (K D).smul_mem a h

lemma rev (g : G) (x : H I) (hx : x ∈ K D) : toEuclideanLin (U R g)ᴴ x ∈ K D := by
  have ht : ∀ y ∈ K D, ∃ z ∈ K D, toEuclideanLin (U R g) z = y := by
    let L := (toEuclideanLin (U R g)).restrict (inv D g)
    have hi : Function.Injective L := by
      intro a b h
      apply Subtype.ext
      have e := congrArg (fun v : K D => toEuclideanLin (U R g)ᴴ v.val) h
      change toEuclideanLin (U R g)ᴴ (toEuclideanLin (U R g) a.val) =
        toEuclideanLin (U R g)ᴴ (toEuclideanLin (U R g) b.val) at e
      simpa only [← app,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,ident] using e
    intro y hy
    obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨y,hy⟩
    exact ⟨z,z.property,congrArg Subtype.val hz⟩
  obtain ⟨z,hz,rfl⟩ := ht x hx
  rw [← app,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,ident]
  exact hz
lemma self_mem : D.vector ∈ K D := by
  have h := rev D 1 _ (gen D 1)
  rw [← app,show (U R 1)ᴴ * U R 1 = 1 from (R.U 1).property.1,ident] at h
  exact h

def P : Matrix I I ℂ := toEuclideanLin.symm (K D).starProjection.toLinearMap
lemma pact (x : H I) : toEuclideanLin (P D) x = (K D).starProjection x := by
  rw [P,LinearEquiv.apply_symm_apply]; rfl
lemma pc (g : G) : U R g * P D = P D * U R g := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [app,app,pact,pact]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (inv D g _ ((K D).starProjection_apply_mem _))
  intro w hw
  rw [← map_sub,← LinearMap.adjoint_inner_right,← toEuclideanLin_conjTranspose_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero _ _ (rev D g w hw)
lemma inside (s : S) (t : Fin (D.r s)) (x : H (Fin (R.d s))) :
    toEuclideanLin (J D s t) x ∈ K D := by
  have hd := diag D (P D) (pc D) (by rw [pact,Submodule.starProjection_eq_self_iff];exact self_mem D) s t
  let v := toEuclideanLin (J D s t) x
  have hv : (J D s t)ᴴ * J D s t = 1 := by simp [iso]
  have he : ⟪v - (K D).starProjection v,v⟫_ℂ = 0 := by
    change ⟪v - (K D).starProjection v,toEuclideanLin (J D s t) x⟫_ℂ = 0
    rw [← LinearMap.adjoint_inner_left,← toEuclideanLin_conjTranspose_eq_adjoint,map_sub,← pact]
    unfold v
    rw [← app,← app,← app,hv,hd,sub_self,inner_zero_left]
  have hf : ⟪v - (K D).starProjection v,v - (K D).starProjection v⟫_ℂ = 0 := by
    rw [inner_sub_right,he,Submodule.starProjection_inner_eq_zero _ _ ((K D).starProjection_apply_mem _),sub_zero]
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp hf)).symm

lemma herm : D.projectorᴴ = D.projector := by
  rw [proj]; simp only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
lemma image (x : H I) : toEuclideanLin D.projector x ∈ K D := by
  rw [proj]
  simp only [map_sum,LinearMap.sum_apply,app]
  exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => inside D s t _
lemma fixJ (s : S) (t : Fin (D.r s)) : D.projector * J D s t = J D s t := by
  rw [proj,Matrix.sum_mul,Finset.sum_eq_single s]
  · rw [Matrix.sum_mul,Finset.sum_eq_single t]
    · rw [Matrix.mul_assoc,iso]; simp
    · intro u _ hu
      rw [Matrix.mul_assoc,iso]; simp [hu]
    · simp
  · intro b _ hb
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun u _ => by
      rw [Matrix.mul_assoc,different D hb,Matrix.mul_zero]
  · simp
lemma fixes (x : H I) (hx : x ∈ K D) : toEuclideanLin D.projector x = x := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    change toEuclideanLin D.projector (toEuclideanLin (U R g) D.vector) = toEuclideanLin (U R g) D.vector
    rw [vec]
    simp only [map_sum,map_smul,← app (U R g),jt,← app D.projector,← Matrix.mul_assoc,fixJ]
  | zero => simp
  | add x y _ _ h k => rw [map_add,h,k]
  | smul a x _ h => rw [map_smul,h]
lemma idemp : D.projector * D.projector = D.projector := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [app,fixes D _ (image D x)]
lemma dim : orbitDimension (R:=R) D.vector = ∑ s, R.d s * D.r s := by
  have hp : LinearMap.IsProj (K D) (toEuclideanLin D.projector) := ⟨image D,fixes D⟩
  have h := hp.trace
  rw [toEuclideanLin_eq_toLin,trace_toLin_eq] at h
  have hd : D.projector.trace = ((∑ s, R.d s * D.r s : ℕ) : ℂ) := by
    rw [proj,trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [trace_sum]
    have e (t : Fin (D.r s)) : (J D s t * (J D s t)ᴴ).trace = (R.d s : ℂ) := by
      rw [trace_mul_comm,iso]; simp
    simp [e,mul_comm]
  exact Nat.cast_injective (R:=ℂ) (h.symm.trans hd)
lemma pos : 0 < ∑ s, R.d s * D.r s := by
  obtain ⟨s,hs⟩ : ∃ s, D.c s ≠ 0 := by
    by_contra! h
    have hw := D.weights
    simp [h] at hw
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨s,Finset.mem_univ _,Nat.mul_pos (R.d_pos s) (Nat.pos_of_ne_zero (mt (D.absent s).mp hs))⟩
end OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {R : FiniteModel G I S}
variable (D : SchmidtInput R)
abbrev N := orbitDimension (R:=R) D.vector
abbrev rho := pureDensity D.vector
lemma jvec (s : S) (t : Fin (D.r s)) :
    toEuclideanLin (J D s t)ᴴ D.vector = wt D s t • D.left s t := by
  rw [vec]
  simp only [map_sum,map_smul,← app]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp [iso,ident]
    · intro u _ hu; simp [iso,Ne.symm hu]
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun u _ => by simp [different D (Ne.symm hb)]
  · simp
lemma coeff (s : S) (t : Fin (D.r s)) :
    Complex.normSq (wt D s t) = Complex.normSq (D.c s) * D.lam s t := by
  rw [wt,map_mul,Complex.normSq_ofReal,← sq,Real.sq_sqrt (D.lam_pos s t).le]
lemma mass (s : S) : (∑ t, Complex.normSq (wt D s t)) = Complex.normSq (D.c s) := by
  simp_rw [coeff,← Finset.mul_sum]
  by_cases hc : D.c s = 0
  · simp [hc]
  · rw [D.lam_sum s hc,mul_one]
lemma vnorm : ⟪D.vector,D.vector⟫_ℂ = 1 := by
  conv_lhs => rhs; rw [vec]
  simp only [inner_sum,inner_smul_right,← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint,jvec,inner_smul_left]
  have e (s : S) (t : Fin (D.r s)) :
      wt D s t * (conj (wt D s t) * ⟪D.left s t,D.left s t⟫_ℂ) = (Complex.normSq (wt D s t):ℂ) := by
    rw [orthonormal_iff_ite.mp (D.left_orthonormal s),if_pos rfl,mul_one,Complex.mul_conj]
  simp_rw [e,← Complex.ofReal_sum,mass,D.weights,Complex.ofReal_one]
lemma pure_trace (X : Matrix I I ℂ) :
    (X * rho D).trace = ⟪D.vector,toEuclideanLin X D.vector⟫_ℂ := by
  change (X * vecMulVec D.vector.ofLp (star D.vector.ofLp)).trace = _
  rw [mul_vecMulVec,trace_vecMulVec]; rfl
lemma pure_mult (X : Matrix I I ℂ) :
    rho D * X * rho D = (X * rho D).trace • rho D := by
  let v := D.vector.ofLp
  change vecMulVec v (star v) * X * vecMulVec v (star v) =
    (X * vecMulVec v (star v)).trace • vecMulVec v (star v)
  rw [Matrix.mul_assoc,mul_vecMulVec,trace_vecMulVec,mul_vecMulVec]
  ext i j
  simp [vecMulVec,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]
lemma rherm : (rho D)ᴴ = rho D := by ext; simp [rho,pureDensity,mul_comm]
lemma rtrace : (rho D).trace = 1 := by simpa only [Matrix.one_mul,ident,vnorm] using pure_trace D 1
lemma rsq : rho D * rho D = rho D := by simpa [rtrace] using pure_mult D 1
lemma qr : D.projector * rho D = rho D := by
  change D.projector * vecMulVec D.vector.ofLp (star D.vector.ofLp) = _
  rw [mul_vecMulVec,show D.projector *ᵥ D.vector.ofLp = D.vector.ofLp from
    congrArg WithLp.ofLp (fixes D _ (self_mem D))]
  rfl
lemma rq : rho D * D.projector = rho D := by
  simpa only [conjTranspose_mul,herm,rherm] using congrArg Matrix.conjTranspose (qr D)
lemma trblock (s : S) (t u : Fin (D.r s)) :
    ((J D s t)ᴴ * rho D * J D s u).trace =
      if t=u then (Complex.normSq (wt D s t):ℂ) else 0 := by
  rw [trace_mul_cycle,pure_trace,app,← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint,jvec,jvec,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp (D.left_orthonormal s)]
  split
  · subst u; simp [mul_comm,Complex.mul_conj]
  · rename_i h; simp [Ne.symm h]
def avg (R : FiniteModel G I S) (X : Matrix I I ℂ) := ∫ g, densityOrbit R X g ∂(R.dg)
lemma intg (R : FiniteModel G I S) (X : Matrix I I ℂ) :
    Integrable (densityOrbit R X) R.dg := by
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  exact (R.continuous_conjugation X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma commute (R : FiniteModel G I S) (X : Matrix I I ℂ) (g : G) :
    U R g * avg R X = avg R X * U R g := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun Y => U R g * Y * (U R g)ᴴ
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have e (h : G) : L (densityOrbit R X h) = densityOrbit R X (g*h) := by
    change U R g * (U R h * X * (U R h)ᴴ) * (U R g)ᴴ = U R (g*h) * X * (U R (g*h))ᴴ
    have z : R.phase g h * star (R.phase g h) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,R.phase_norm];simp
    rw [show U R (g*h) = R.phase g h • (U R g * U R h) from R.mul_phase g h]
    simp only [conjTranspose_smul,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      z,show star (R.phase g h) * R.phase g h = 1 by rw [mul_comm,z],one_smul,Matrix.mul_assoc]
  have hh : L.toContinuousLinearMap (avg R X) = avg R X := by
    unfold avg
    rw [← L.toContinuousLinearMap.integral_comp_comm (intg R X)]
    change (∫ h, L (densityOrbit R X h) ∂(R.dg)) = _
    simp_rw [e]
    have m : Measurable (fun h => g*h) := (continuous_const.mul continuous_id).measurable
    have a := integral_map (μ:=R.dg) m.aemeasurable (f:=densityOrbit R X)
      (by rw [R.haar_left]; exact (intg R X).aestronglyMeasurable)
    rw [R.haar_left] at a
    exact a.symm
  change U R g * avg R X * (U R g)ᴴ = avg R X at hh
  simpa only [Matrix.mul_assoc,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,
    Matrix.mul_one] using congrArg (fun M => M * U R g) hh
lemma block_avg (X : Matrix I I ℂ) (s : S) (t u : Fin (D.r s)) :
    ((J D s t)ᴴ * avg R X * J D s u).trace = ((J D s t)ᴴ * X * J D s u).trace := by
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  let L : Matrix I I ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => ((J D s t)ᴴ * Y * J D s u).trace
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have e (g : G) : L (densityOrbit R X g) = L X := by
    have h : (U R g)ᴴ * J D s u = J D s u * (V R s g)ᴴ := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose (dual D s u g).symm
    change ((J D s t)ᴴ * (U R g * X * (U R g)ᴴ) * J D s u).trace = ((J D s t)ᴴ * X * J D s u).trace
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← dual,Matrix.mul_assoc _ (U R g)ᴴ,h,
      ← Matrix.mul_assoc,trace_mul_cycle]
    simp only [← Matrix.mul_assoc,show (V R s g)ᴴ * V R s g = 1 from (R.rep s g).property.1,Matrix.one_mul]
  change L.toContinuousLinearMap (avg R X) = L X
  rw [avg,← L.toContinuousLinearMap.integral_comp_comm (intg R X)]
  change (∫ g, L (densityOrbit R X g) ∂(R.dg)) = _
  simp_rw [e]
  simp
lemma trace_seed {X : Matrix I I ℂ} (h : IsSeed R X) (s : S) (t : Fin (D.r s)) :
    ((J D s t)ᴴ * X * J D s t).trace = (R.d s:ℂ) := by
  rw [← block_avg,show avg R X = 1 from h.2.2.2]
  simp [iso]
lemma qtrace {X : Matrix I I ℂ} (h : IsSeed R X) :
    (X * D.projector).trace = (N D : ℂ) := by
  rw [proj,Matrix.mul_sum,trace_sum,N,dim]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum,trace_sum]
  have e (t : Fin (D.r s)) : (X * (J D s t * (J D s t)ᴴ)).trace = (R.d s:ℂ) := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,trace_seed D h]
  simp [e,mul_comm]

lemma upper {X : Matrix I I ℂ} (h : IsSeed R X) :
    likelihood X (rho D) ≤ (N D:ℝ) ∧
      (likelihood X (rho D) = (N D:ℝ) → D.projector * X * D.projector = (N D:ℂ) • rho D) := by
  let B := D.projector - rho D
  have hb : Bᴴ = B := by simp only [B,conjTranspose_sub,herm,rherm]
  have bb : B * B = B := by simp [B,Matrix.sub_mul,Matrix.mul_sub,idemp,qr,rq,rsq]
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
  change X = Fᴴ * F at hF
  have e : ((F*B)ᴴ * (F*B)).trace = (N D:ℂ) - (X * rho D).trace := by
    rw [conjTranspose_mul,hb,← Matrix.mul_assoc,Matrix.mul_assoc B Fᴴ,← hF,trace_mul_cycle,
      bb,trace_mul_comm]
    unfold B
    rw [Matrix.mul_sub,trace_sub,qtrace D h]
  have hp := (posSemidef_conjTranspose_mul_self (F*B)).trace_nonneg
  rw [e,Complex.nonneg_iff,Complex.sub_re,Complex.natCast_re,Complex.sub_im,Complex.natCast_im] at hp
  refine ⟨sub_nonneg.mp hp.1,fun he => ?_⟩
  change (X * rho D).trace.re = (N D:ℝ) at he
  have ht : (X * rho D).trace = (N D:ℂ) :=
    Complex.ext (by simpa using he) (by simp; linarith [hp.2])
  rw [ht,sub_self,trace_conjTranspose_mul_self_eq_zero_iff] at e
  unfold B at e
  rw [Matrix.mul_sub,sub_eq_zero] at e
  have ee := congrArg Matrix.conjTranspose e
  simp only [conjTranspose_mul,herm,rherm] at ee
  rw [hF,← Matrix.mul_assoc,ee,Matrix.mul_assoc _ F,e,← Matrix.mul_assoc,Matrix.mul_assoc _ Fᴴ,
    ← hF,pure_mult,ht]

lemma weights_iff :
    (∀ s t, (N D : ℝ) * Complex.normSq (wt D s t) = R.d s) ↔ D.Balanced := by
  have hn : 0 < N D := by rw [N,dim];exact pos D
  have nn : (N D:ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hc (s : S) : (N D:ℝ) * Complex.normSq (D.c s) = (R.d s:ℝ) * D.r s := by
      rw [← mass,Finset.mul_sum]
      simp [h,mul_comm]
    constructor
    · intro s
      rw [eq_div_iff nn,mul_comm,Nat.cast_mul]; exact hc s
    · intro s t
      have e := h s t
      rw [coeff,← mul_assoc,hc,mul_assoc] at e
      have hh := mul_left_cancel₀ (show (R.d s:ℝ) ≠ 0 by exact_mod_cast (R.d_pos s).ne')
        (e.trans (mul_one _).symm)
      exact eq_inv_of_mul_eq_one_right hh
  · rintro ⟨hc,hl⟩ s t
    have hr : (D.r s:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt).ne'
    rw [coeff,hl,hc,Nat.cast_mul]
    change (N D:ℝ) * ((R.d s:ℝ) * D.r s / N D * (D.r s:ℝ)⁻¹) = _
    field_simp

lemma necessary {X : Matrix I I ℂ} (h : IsSeed R X) (he : likelihood X (rho D) = N D) :
    D.Balanced := by
  apply (weights_iff D).mp
  intro s t
  have ff : (J D s t)ᴴ * D.projector = (J D s t)ᴴ := by
    simpa [herm] using congrArg Matrix.conjTranspose (fixJ D s t)
  have e := congrArg (fun M => ((J D s t)ᴴ * M * J D s t).trace) ((upper D h).2 he)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ff,Matrix.mul_assoc,fixJ,trace_seed D h,
    Matrix.mul_smul,Matrix.smul_mul,trace_smul,trblock,if_pos rfl,smul_eq_mul] at e
  exact_mod_cast e.symm

lemma qcomm (g : G) : U R g * D.projector = D.projector * U R g := by
  rw [proj]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_assoc,jt,Matrix.mul_assoc,dual,Matrix.mul_assoc]
lemma support (Y : Matrix I I ℂ) (hy : D.projector * Y * D.projector = Y) :
    D.projector * avg R Y * D.projector = avg R Y := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun X => D.projector * X * D.projector
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  change L.toContinuousLinearMap (avg R Y) = _
  rw [avg,← L.toContinuousLinearMap.integral_comp_comm (intg R Y)]
  apply integral_congr_ae
  filter_upwards with g
  have h : (U R g)ᴴ * D.projector = D.projector * (U R g)ᴴ := by
    simpa only [conjTranspose_mul,herm] using congrArg Matrix.conjTranspose (qcomm D g).symm
  change D.projector * (U R g * Y * (U R g)ᴴ) * D.projector = U R g * Y * (U R g)ᴴ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← qcomm,Matrix.mul_assoc _ (U R g)ᴴ,h,
    ← Matrix.mul_assoc,Matrix.mul_assoc (U R g),Matrix.mul_assoc (U R g),hy]

lemma vanishes (Y : Matrix I I ℂ) (hy : D.projector * Y * D.projector = Y)
    (ht : ∀ s (t u : Fin (D.r s)), ((J D s t)ᴴ * Y * J D s u).trace = 0) :
    avg R Y = 0 := by
  have z (s b : S) (t : Fin (D.r s)) (u : Fin (D.r b)) :
      (J D s t)ᴴ * avg R Y * J D b u = 0 := by
    have he (g : G) : V R s g * ((J D s t)ᴴ * avg R Y * J D b u) =
        (J D s t)ᴴ * avg R Y * J D b u * V R b g := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dual,Matrix.mul_assoc _ (U R g),commute]
      simp only [Matrix.mul_assoc,jt]
    by_cases hb : s=b
    · subst b
      obtain ⟨c,hc⟩ := scalar R s _ he
      have hh := block_avg D Y s t u
      rw [hc,trace_smul,trace_one,Fintype.card_fin,ht,smul_eq_mul] at hh
      rw [hc,(mul_eq_zero.mp hh).resolve_right (by exact_mod_cast (R.d_pos s).ne'),zero_smul]
    exact R.inequivalent s b hb _ he
  rw [← support D Y hy,proj]
  simp only [Matrix.sum_mul]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  simp only [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun u _ => ?_
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (J D s t),Matrix.mul_assoc (J D s t),z,
    Matrix.mul_zero,Matrix.zero_mul]

lemma sufficient (hb : D.Balanced) :
    ∃ X, IsSeed R X ∧ likelihood X (rho D) = N D := by
  let Y := (N D:ℂ) • rho D - D.projector
  have hy : avg R Y = 0 := by
    apply vanishes D
    · simp only [Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,qr,rq,idemp]
    intro s t u
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sub,trace_smul,
      trblock,Matrix.mul_assoc,fixJ,iso,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,smul_eq_mul]
    by_cases he : t=u
    · rw [if_pos he,if_pos he,one_mul,sub_eq_zero]
      exact_mod_cast (weights_iff D).mpr hb s t
    · simp [he]
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  have hi : avg R (1+Y) = 1 := by
    have e : densityOrbit R (1+Y) = fun g => 1 + densityOrbit R Y g := by
      funext g
      simp only [densityOrbit,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
        show (R.U g : Matrix I I ℂ) * (R.U g : Matrix I I ℂ)ᴴ = 1 from (R.U g).property.2]
    rw [avg,e,integral_add (integrable_const _) (intg R Y),show (∫ g, densityOrbit R Y g ∂(R.dg)) = 0 from hy]
    simp
  have hp : (1 + Y).PosSemidef := by
    have a : (1 - D.projector).PosSemidef := by
      have e : (1 - D.projector)ᴴ * (1 - D.projector) = 1 - D.projector := by
        rw [conjTranspose_sub,conjTranspose_one,herm,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
          Matrix.mul_one,idemp,sub_self,sub_zero]
      rw [← e]
      exact posSemidef_conjTranspose_mul_self _
    have b : (rho D).PosSemidef := by
      simpa only [rherm,rsq] using posSemidef_conjTranspose_mul_self (rho D)
    rw [show (1 + Y) = (1 - D.projector) + (N D:ℂ) • rho D by unfold Y; abel]
    exact a.add (b.smul (by simp [Complex.nonneg_iff]))
  refine ⟨1+Y,⟨hp,(R.continuous_conjugation _).measurable,intg R _,hi⟩,?_⟩
  simp only [likelihood,effectProb,Y,Matrix.add_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.smul_mul,
    qr,rsq,trace_add,trace_sub,trace_smul,rtrace,smul_eq_mul]
  simp
end OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {R : FiniteModel G I S}
variable (D : SchmidtInput R)
abbrev T := pureDensity D.eta
def b (s : S) := (Real.sqrt (R.d s) : ℂ) * (D.c s / (‖D.c s‖ : ℂ))
def a (s : S) (t : Fin (D.r s)) :=
  ‖D.c s‖ * Real.sqrt (D.lam s t) / Real.sqrt (R.d s)
def L := ∑ s, ∑ t, a D s t * R.d s
def W := ∑ s, ∑ t, (a D s t : ℂ) • (J D s t * (J D s t)ᴴ)
lemma ap (s : S) (t : Fin (D.r s)) : 0 < a D s t := by
  have hc : D.c s ≠ 0 := fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) ((D.absent s).mpr h)
  have := D.lam_pos s t
  have := R.d_pos s
  unfold a; positivity
lemma lp : 0 < L D := by
  obtain ⟨s,hs⟩ : ∃ s, D.c s ≠ 0 := by
    by_contra! h
    have hw := D.weights
    simp [h] at hw
  have : Nonempty (Fin (D.r s)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (mt (D.absent s).mp hs))
  have h (u : S) (t : Fin (D.r u)) : 0 < a D u t * R.d u :=
    mul_pos (ap D u t) (by exact_mod_cast R.d_pos u)
  exact Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun t _ => (h u t).le)
    ⟨s,Finset.mem_univ s,Finset.sum_pos (fun t _ => h s t) Finset.univ_nonempty⟩
lemma fm : D.formula = L D ^ 2 := by
  unfold L SchmidtInput.formula
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hd : (Real.sqrt (R.d s)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast R.d_pos s)).ne'
  rw [Real.sqrt_mul (D.lam_pos s t).le,a,div_mul_eq_mul_div,eq_div_iff hd]
  rw [mul_assoc, mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_assoc]
lemma ab (s : S) (t : Fin (D.r s)) : (a D s t : ℂ) * b D s = wt D s t := by
  have hc : D.c s ≠ 0 := fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) ((D.absent s).mpr h)
  have hd : (Real.sqrt (R.d s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by exact_mod_cast R.d_pos s)).ne'
  have hn : (‖D.c s‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  unfold a b wt; push_cast; field_simp
lemma bs (s : S) (t : Fin (D.r s)) : Complex.normSq (b D s) = R.d s := by
  have hc : D.c s ≠ 0 := fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) ((D.absent s).mpr h)
  rw [Complex.normSq_eq_norm_sq,b,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hc),mul_one,Real.sq_sqrt (by positivity)]
lemma eta : D.eta = ∑ s, ∑ t, b D s • toEuclideanLin (J D s t) (D.left s t) := by
  unfold SchmidtInput.eta
  refine Finset.sum_congr rfl fun s _ => ?_
  change b D s • toEuclideanLin (R.embed s) (∑ t, tensorVec (D.left s t) (D.right s t)) = _
  simp only [map_sum,Finset.smul_sum,J,app,inc_act]
lemma jeta (s : S) (t : Fin (D.r s)) :
    toEuclideanLin (J D s t)ᴴ D.eta = b D s • D.left s t := by
  rw [eta]
  simp only [map_sum,map_smul,← app]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp [iso,ident]
    · intro u _ hu; simp [iso,Ne.symm hu]
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun u _ => by simp [different D (Ne.symm hb)]
  · simp
lemma tpure (X : Matrix I I ℂ) :
    (X * T D).trace = ⟪D.eta,toEuclideanLin X D.eta⟫_ℂ := by
  change (X * vecMulVec D.eta.ofLp (star D.eta.ofLp)).trace = _
  rw [mul_vecMulVec,trace_vecMulVec]; rfl
lemma tblock (s : S) (t u : Fin (D.r s)) :
    ((J D s t)ᴴ * T D * J D s u).trace =
      if t=u then (Complex.normSq (b D s):ℂ) else 0 := by
  rw [trace_mul_cycle,tpure,app,← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint,jeta,jeta,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp (D.left_orthonormal s)]
  split
  · subst u; simp [mul_comm,Complex.mul_conj]
  · rename_i h; simp [Ne.symm h]
lemma wh : (W D)ᴴ = W D := by
  simp only [W,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_mul,conjTranspose_conjTranspose]
lemma th : (T D)ᴴ = T D := by ext; simp [T,pureDensity,mul_comm]
lemma we : toEuclideanLin (W D) D.eta = D.vector := by
  rw [vec]
  simp only [W,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,app,jeta,smul_smul,ab]
lemma wtw : W D * T D * W D = rho D := by
  have e : W D * T D = vecMulVec D.vector.ofLp (star D.eta.ofLp) := by
    change W D * vecMulVec D.eta.ofLp _ = _
    rw [mul_vecMulVec,show W D *ᵥ D.eta.ofLp = D.vector.ofLp from congrArg WithLp.ofLp (we D)]
    rfl
  have f : T D * W D = vecMulVec D.eta.ofLp (star D.vector.ofLp) := by
    simpa only [conjTranspose_mul,wh,th,conjTranspose_vecMulVec,star_star] using congrArg Matrix.conjTranspose e
  rw [Matrix.mul_assoc,f,mul_vecMulVec,show W D *ᵥ D.eta.ofLp = D.vector.ofLp from congrArg WithLp.ofLp (we D)]
  rfl
lemma trW (X : Matrix I I ℂ) (h : ∀ s t, ((J D s t)ᴴ * X * J D s t).trace = R.d s) :
    (X * W D).trace = (L D : ℂ) := by
  simp only [W,L,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_assoc,trace_mul_cycle,h]
lemma tmult (X : Matrix I I ℂ) :
    T D * X * T D = (X * T D).trace • T D := by
  let v := D.eta.ofLp
  change vecMulVec v (star v) * X * vecMulVec v (star v) =
    (X * vecMulVec v (star v)).trace • vecMulVec v (star v)
  rw [Matrix.mul_assoc,mul_vecMulVec,trace_vecMulVec,mul_vecMulVec]
  ext i j
  simp [vecMulVec,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]
lemma ttw : (T D * W D).trace = (L D:ℂ) := by
  apply trW
  intro s t
  rw [tblock,if_pos rfl,bs D s t,Complex.ofReal_natCast]
lemma tq : T D * D.projector = T D := by
  have eq : toEuclideanLin D.projector D.eta = D.eta := by
    rw [eta]
    simp only [map_sum,map_smul,← app,fixJ]
  have e : D.projector * T D = T D := by
    change D.projector * vecMulVec D.eta.ofLp (star D.eta.ofLp) = _
    rw [mul_vecMulVec,show D.projector *ᵥ D.eta.ofLp = D.eta.ofLp from congrArg WithLp.ofLp eq]
    rfl
  simpa only [conjTranspose_mul,herm,th] using congrArg Matrix.conjTranspose e
lemma tt : (T D * rho D).trace = (L D:ℂ)^2 := by
  rw [← wtw,← Matrix.mul_assoc,← Matrix.mul_assoc,tmult,trace_mul_comm (W D),ttw,
    Matrix.smul_mul,trace_smul,smul_eq_mul,ttw,sq]
lemma wpos (F : Matrix I I ℂ) : 0 ≤ (F * W D * Fᴴ).trace.re ∧
    ((F * W D * Fᴴ).trace.re = 0 → F * D.projector = 0) := by
  let f := fun s (t : Fin (D.r s)) => (F * J D s t * (F * J D s t)ᴴ).trace
  have e : (F * W D * Fᴴ).trace.re = ∑ s, ∑ t, a D s t * (f s t).re := by
    simp only [W,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
      trace_smul,smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul,f,conjTranspose_mul,Matrix.mul_assoc]
  have h (s : S) (t : Fin (D.r s)) : 0 ≤ f s t := (posSemidef_self_mul_conjTranspose _).trace_nonneg
  have hp (s : S) (t : Fin (D.r s)) := mul_nonneg (ap D s t).le (Complex.nonneg_iff.mp (h s t)).1
  rw [e]
  refine ⟨Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => hp s t,fun hz => ?_⟩
  rw [proj]
  simp only [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg fun t _ => hp s t)).mp hz s hs
  have r := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hp s t).mp z t ht
  have hf : f s t = 0 := Complex.ext ((mul_eq_zero.mp r).resolve_left (ap D s t).ne')
    (Complex.nonneg_iff.mp (h s t)).2.symm
  have hx := (posSemidef_self_mul_conjTranspose (F * J D s t)).trace_eq_zero_iff.mp hf
  have hj : (F * J D s t)ᴴ = 0 := conjTranspose_mul_self_eq_zero.mp
    (by rw [conjTranspose_conjTranspose]; exact hx)
  rw [← Matrix.mul_assoc,show F * J D s t = 0 by simpa using congrArg Matrix.conjTranspose hj,
    Matrix.zero_mul]
def B := (L D:ℂ) • (1 : Matrix I I ℂ) - W D * T D
lemma gap : B D * W D * (B D)ᴴ = ((L D:ℂ)^2) • W D - (L D:ℂ) • rho D := by
  have h : rho D * (T D * W D) = (L D:ℂ) • rho D := by
    rw [← wtw,show W D * T D * W D * (T D * W D) = W D * (T D * W D * T D) * W D by
      simp only [Matrix.mul_assoc],tmult,trace_mul_comm (W D),ttw,Matrix.mul_smul,Matrix.smul_mul]
  have hb : (B D)ᴴ = (L D:ℂ) • (1 : Matrix I I ℂ) - T D * W D := by
    simp only [B,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      conjTranspose_one,conjTranspose_mul,wh,th]
  rw [hb,B,Matrix.sub_mul,wtw,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,← Matrix.mul_assoc (W D),wtw,h,sub_self,
    sub_zero,smul_sub,smul_smul,sq]
lemma optimal {X : Matrix I I ℂ} (hx : IsSeed R X) :
    likelihood X (rho D) ≤ D.formula ∧
    (likelihood X (rho D) = D.formula ↔ D.projector * X * D.projector = T D) := by
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.1.nonneg
  change X = Fᴴ * F at hF
  have e : (F * B D * W D * (F * B D)ᴴ).trace.re =
      L D * (L D ^ 2 - (X * rho D).trace.re) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,
      show Fᴴ * (F * B D * W D) * (B D)ᴴ = (Fᴴ * F) * (B D * W D * (B D)ᴴ) by simp only [Matrix.mul_assoc],gap,← hF,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_smul,trace_smul,trW D X (trace_seed D hx)]
    simp [smul_eq_mul,Complex.mul_re,pow_two]
    <;> ring
  have hw := wpos D (F * B D)
  rw [e] at hw
  rw [fm]
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hw.1 (lp D)),?_,?_⟩
  · intro he
    change (X * rho D).trace.re = L D ^ 2 at he
    have ht : (X * rho D).trace = (L D:ℂ)^2 := by
      have hm := trace_conjTranspose (X * rho D)
      rw [conjTranspose_mul,rherm,hx.1.1.eq,trace_mul_comm,Complex.star_def] at hm
      apply Complex.ext
      · rw [← Complex.ofReal_pow,Complex.ofReal_re,he]
      · have hh := congrArg Complex.im hm
        simp only [Complex.conj_im] at hh
        rw [← Complex.ofReal_pow,Complex.ofReal_im]; linarith
    have h := hw.2 (by rw [he,sub_self,mul_zero])
    rw [B,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.mul_assoc _ (W D * T D),Matrix.mul_assoc (W D),tq,sub_eq_zero] at h
    have hh := congrArg (fun M => Mᴴ * M) h
    simp only [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,
      wh,th,herm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq] at hh
    have z : ((T D * W D) * Fᴴ) * (F * (W D * T D)) = (L D:ℂ)^2 • T D := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,← hF]
      rw [show T D * W D * (X * (W D * T D)) = T D * (W D * X * W D) * T D by
        simp only [Matrix.mul_assoc],tmult,
        show W D * X * W D * T D = W D * (X * (W D * T D)) by simp only [Matrix.mul_assoc],
        trace_mul_comm (W D),Matrix.mul_assoc X,wtw,ht]
    rw [z,← Matrix.mul_assoc,Matrix.mul_assoc D.projector Fᴴ,← hF] at hh
    exact smul_right_injective _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (lp D).ne')) hh
  · intro he
    have z := tt D
    rw [← he,Matrix.mul_assoc _ D.projector,qr,trace_mul_cycle,rq] at z
    unfold likelihood effectProb
    rw [trace_mul_comm,z,← Complex.ofReal_pow,Complex.ofReal_re]
lemma existsOpt : ∃ X, IsSeed R X ∧ D.projector * X * D.projector = T D := by
  have qt : D.projector * T D = T D := by
    simpa only [conjTranspose_mul,herm,th] using congrArg Matrix.conjTranspose (tq D)
  let Y := T D - D.projector
  have hy : avg R Y = 0 := by
    apply vanishes D
    · simp only [Y,Matrix.mul_sub,Matrix.sub_mul,qt,tq,idemp]
    intro s t u
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub,tblock,Matrix.mul_assoc,fixJ,iso,
      trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,bs D s t,Complex.ofReal_natCast]
    split <;> simp
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  have hi : avg R (1+Y) = 1 := by
    have e : densityOrbit R (1+Y) = fun g => 1 + densityOrbit R Y g := by
      funext g
      simp only [densityOrbit,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
        show (R.U g : Matrix I I ℂ) * (R.U g : Matrix I I ℂ)ᴴ = 1 from (R.U g).property.2]
    rw [avg,e,integral_add (integrable_const _) (intg R Y),show (∫ g, densityOrbit R Y g ∂(R.dg)) = 0 from hy]
    simp
  have hp : (1 + Y).PosSemidef := by
    have a : (1 - D.projector).PosSemidef := by
      have e : (1 - D.projector)ᴴ * (1 - D.projector) = 1 - D.projector := by
        rw [conjTranspose_sub,conjTranspose_one,herm,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
          Matrix.mul_one,idemp,sub_self,sub_zero]
      rw [← e]
      exact posSemidef_conjTranspose_mul_self _
    have ht : (T D).PosSemidef := by
      let M : Matrix I Unit ℂ := Matrix.of fun i _ => D.eta i
      have he : T D = M * Mᴴ := by ext i j; simp [T,pureDensity,M,Matrix.mul_apply]
      rw [he]; exact posSemidef_self_mul_conjTranspose _
    rw [show (1 + Y) = (1 - D.projector) + T D by unfold Y; abel]
    exact a.add ht
  refine ⟨1+Y,⟨hp,(R.continuous_conjugation _).measurable,intg R _,hi⟩,?_⟩
  simp only [Y,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,
    qt,tq,idemp]
  abel
lemma cov (X : Matrix I I ℂ) (g : G) :
    effectProb (densityOrbit R X g) (densityOrbit R (rho D) g) = likelihood X (rho D) := by
  have e : (U R g)ᴴ * U R g = 1 := (R.U g).property.1
  change (U R g * X * (U R g)ᴴ * (U R g * rho D * (U R g)ᴴ)).trace.re = (X * rho D).trace.re
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (U R g)ᴴ,e,Matrix.mul_one,
    trace_mul_cycle]
  simp only [← Matrix.mul_assoc,e,Matrix.one_mul]
end OrbitProof
open OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {R : FiniteModel G I S}
variable (D : SchmidtInput R)
lemma cfc_col {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix I I ℂ) (h : M.IsHermitian)
    (Z : Matrix I A ℂ) (r : ℝ) (hr : 0 < r) (e : M * Z = (r:ℂ)^2 • Z) :
    inverseSqrt M * Z = ((r:ℂ)⁻¹) • Z := by
  let V : Matrix I I ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have vh : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have sp : M = V * diagonal (fun i => (h.eigenvalues i:ℂ)) * Vᴴ := by
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hh : inverseSqrt M = V * diagonal (fun i => (((Real.sqrt (h.eigenvalues i))⁻¹:ℝ):ℂ)) * Vᴴ := by
    rw [inverseSqrt,h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have eq := congrArg (fun Y => Vᴴ * Y) e
  change Vᴴ * (M * Z) = Vᴴ * ((r:ℂ)^2 • Z) at eq
  rw [sp,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
    Matrix.mul_assoc,Matrix.mul_smul] at eq
  have ee : diagonal (fun i => (((Real.sqrt (h.eigenvalues i))⁻¹:ℝ):ℂ)) * (Vᴴ * Z) =
      (r:ℂ)⁻¹ • (Vᴴ * Z) := by
    ext i j
    have hi := congrArg (fun N => N i j) eq
    simp only [diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hi ⊢
    by_cases hz : (Vᴴ * Z) i j = 0
    · simp [hz]
    have hi' : h.eigenvalues i = r ^ 2 := by exact_mod_cast mul_right_cancel₀ hz hi
    rw [hi',Real.sqrt_sq hr.le,Complex.ofReal_inv]
  rw [hh,Matrix.mul_assoc,Matrix.mul_assoc,ee,Matrix.mul_smul,← Matrix.mul_assoc,vh,Matrix.one_mul]

abbrev frameD := frame (R:=R) D.vector
lemma frame_col (s : S) (t : Fin (D.r s)) :
    frameD D * J D s t = (a D s t : ℂ)^2 • J D s t := by
  have comm : ∀ g, U R g * frameD D = frameD D * U R g := commute R (rho D)
  have hq : D.projector * frameD D * D.projector = frameD D :=
    support D _ (by rw [qr,rq])
  have he (b : S) (u : Fin (D.r b)) (g : G) :
      V R b g * ((J D b u)ᴴ * frameD D * J D s t) =
       (J D b u)ᴴ * frameD D * J D s t * V R s g := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dual,Matrix.mul_assoc _ (U R g),comm]
    simp only [Matrix.mul_assoc,jt]
  have eq (u : Fin (D.r s)) :
      (J D s u)ᴴ * frameD D * J D s t = (if u=t then (a D s t:ℂ)^2 else 0) • 1 := by
    obtain ⟨c,hc⟩ := scalar R s _ (he s u)
    have h := block_avg D (rho D) s u t
    change ((J D s u)ᴴ * frameD D * J D s t).trace = _ at h
    rw [hc,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,trblock] at h
    rw [hc]
    congr 1
    apply mul_right_cancel₀ (show (R.d s:ℂ) ≠ 0 by exact_mod_cast (R.d_pos s).ne')
    rw [h]
    by_cases hu : u = t
    · subst u
      rw [if_pos rfl,if_pos rfl,← ab, map_mul,Complex.normSq_ofReal,bs D s t]
      push_cast; ring
    · simp [hu]
  rw [← hq,Matrix.mul_assoc,fixJ,proj,Matrix.sum_mul,Matrix.sum_mul,
    Finset.sum_eq_single s]
  · rw [Matrix.sum_mul,Matrix.sum_mul,Finset.sum_eq_single t]
    · rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ (frameD D),eq]; simp
    · intro u _ hu
      rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ (frameD D),eq]; simp [hu]
    · simp
  · intro b _ hb
    rw [Matrix.sum_mul,Matrix.sum_mul]
    exact Finset.sum_eq_zero fun u _ => by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ (frameD D),R.inequivalent b s hb _ (he b u),Matrix.mul_zero]
  · simp
lemma frame_sum : frameD D = ∑ s, ∑ t, (a D s t : ℂ)^2 • (J D s t * (J D s t)ᴴ) := by
  have hq : D.projector * frameD D * D.projector = frameD D :=
    support D _ (by rw [qr,rq])
  have hr : frameD D * D.projector = frameD D := by
    calc
      _ = D.projector * frameD D * D.projector * D.projector := by rw [hq]
      _ = _ := by rw [Matrix.mul_assoc,idemp,hq]
  conv_lhs => rw [← hr,proj]
  simp only [Matrix.mul_sum,← Matrix.mul_assoc,frame_col,Matrix.smul_mul]
lemma frame_herm : (frameD D).IsHermitian := by
  change (frameD D)ᴴ = _
  rw [frame_sum]
  simp only [conjTranspose_sum,conjTranspose_smul,star_pow,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_mul,conjTranspose_conjTranspose]
lemma invket : act (inverseSqrt (frameD D)) D.vector = D.eta := by
  change toEuclideanLin (inverseSqrt (frameD D)) D.vector = _
  rw [eta,vec]
  simp only [map_sum,map_smul,← app]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [cfc_col _ (frame_herm D) _ _ (ap D s t) (frame_col D s t),map_smul,
    LinearMap.smul_apply,← ab,smul_smul,mul_comm (a D s t:ℂ),mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ap D s t).ne'),mul_one]
lemma explicitFrame : frameD D =
      ∑ s, R.embed s * Matrix.kronecker
        (((Complex.normSq (D.c s) / R.d s : ℝ) : ℂ) •
          (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ))
        (∑ t, (D.lam s t : ℂ) • QAlgorithms.pureDensity (D.right s t)) * (R.embed s)ᴴ := by
  rw [frame_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e (t : Fin (D.r s)) : (a D s t : ℂ)^2 =
      ((Complex.normSq (D.c s) / R.d s : ℝ):ℂ) * (D.lam s t:ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,a,div_pow,mul_pow,Real.sq_sqrt (D.lam_pos s t).le,
      Real.sq_sqrt (by positivity),Complex.normSq_eq_norm_sq]
    ring_nf
  have h : Matrix.kronecker
        (((Complex.normSq (D.c s) / R.d s : ℝ) : ℂ) •
          (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ))
        (∑ t, (D.lam s t : ℂ) • pureDensity (D.right s t)) =
      ∑ t, (a D s t:ℂ)^2 • (inc (Fin (R.d s)) (D.right s t) *
        (inc (Fin (R.d s)) (D.right s t))ᴴ) := by
    simp_rw [inc_proj]
    ext i j
    simp only [Matrix.sum_apply,Matrix.kronecker,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h,Matrix.mul_sum]
  erw [Matrix.sum_mul]
  simp only [J,conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
end OrbitProof
open OrbitProof

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]

/-- PDF p.8, Remark II: Haar frame, its explicit block form, and the
square-root vector, with existence of a normalized full-space completion. -/
theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) (D : SchmidtInput R) :
    frame (R := R) D.vector =
      ∑ s, R.embed s * Matrix.kronecker
        (((Complex.normSq (D.c s) / R.d s : ℝ) : ℂ) •
          (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ))
        (∑ t, (D.lam s t : ℂ) • QAlgorithms.pureDensity (D.right s t)) * (R.embed s)ᴴ ∧
    QAlgorithms.act (inverseSqrt (frame (R := R) D.vector)) D.vector = D.eta ∧
    (∃ Xi, IsSeed R Xi ∧
      D.projector * Xi * D.projector = QAlgorithms.pureDensity D.eta ∧
      likelihood Xi (QAlgorithms.pureDensity D.vector) = D.formula) := by
  obtain ⟨X,hx,e⟩ := existsOpt D
  exact ⟨explicitFrame D,invket D,X,hx,e,(optimal D hx).2.mpr e⟩

end
