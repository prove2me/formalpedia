-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P60.diamond_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:14.123606+00:00
-- url     : https://prove2.me/submissions/aae65c2f-1b0b-4193-8826-0d466dc304a8

import Mathlib.Topology.Sion
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Definitions.hex_41.hex_28.Def_QAlgorithms_Papers_Independent_Information100_P60
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace DiamondGeometry
variable {d : ℕ}
local notation "M" => Mat (Fin d)
local notation "U" => unitaryGroup (Fin d) ℂ
def conjMap (T : U) : Maps d d :=
  (Unitary.conjStarAlgAut ℂ M T).toAlgEquiv.toLinearMap.toContinuousLinearMap

theorem conj_apply (T : U) (X : M) : conjMap T X=(T:M)*X*(T:M)ᴴ := rfl

theorem family_mem {q} (w : Fin q → ℝ) (u : Fin q → U) (hw : ∀ j, 0≤w j) (hs : ∑ j,w j=1) :
    (∑ j, w j • conjMap (u j)) ∈ MU d := by
  let E (j) := (Real.sqrt (w j) : ℂ) • (u j : M)
  have sq j : (Real.sqrt (w j) : ℂ)*(Real.sqrt (w j) : ℂ)=w j := by exact_mod_cast Real.mul_self_sqrt (hw j)
  have hE j : (E j)ᴴ*E j=(w j : ℂ) • (1:M) := by
    simp only [E,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,
      show (u j:M)ᴴ*(u j:M)=1 from Unitary.coe_star_mul_self _]
  have apply_eq (X : M) : (∑ j,w j • conjMap (u j)) X=∑ j,(w j:ℂ) • ((u j:M)*X*(u j:M)ᴴ) := by
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,conj_apply]; ext i j; simp [Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul]
  refine ⟨⟨q,E,?_,?_⟩,q,w,u,hw,hs,apply_eq⟩
  · change ∑ j,(E j)ᴴ*E j=1
    simp only [hE,← Finset.sum_smul,← Complex.ofReal_sum,hs,Complex.ofReal_one,one_smul]
  · intro X; rw [apply_eq]
    unfold krausApply
    apply Finset.sum_congr rfl; intro j _
    simp only [E,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

theorem hull_mem {F : Maps d d} (h : F ∈ MU d) :
    F ∈ convexHull ℝ (Set.range (conjMap (d:=d))) := by
  obtain ⟨_,q,w,u,hw,hs,eq⟩ := h
  apply mem_convexHull_of_exists_fintype (s:=Set.range (conjMap (d:=d))) w (fun i => conjMap (u i)) hw hs (fun i => ⟨_,rfl⟩)
  ext X j k
  simp [eq,conj_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]

private theorem family_range (m : ℕ) (hd : 0<d) :
    IsCompact (Set.range (fun p : stdSimplex ℝ (Fin m) × (Fin m → U) => ∑ i, p.1.val i • conjMap (p.2 i))) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  haveI : CompactSpace U := by
    apply isCompact_iff_compactSpace.mp
    have c : IsClosed (unitaryGroup (Fin d) ℂ : Set M) := by
      change IsClosed ({A : M | star A*A=1} ∩ {A : M | A*star A=1})
      exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
    apply (isCompact_closedBall (0:M) 1).of_isClosed_subset c
    intro A ha; rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_eq (CStarRing.norm_coe_unitary (⟨A,ha⟩ : U))
  have hcon : Continuous (conjMap (d:=d)) := by
    apply continuous_clm_apply.mpr; intro X
    simp only [conj_apply]
    exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
  apply isCompact_range
  apply continuous_finset_sum; intro i _
  exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (hcon.comp ((continuous_apply i).comp continuous_snd)))

theorem compact_MU (d : ℕ) (hd : 0<d) : IsCompact (MU d) := by
  classical
  let L := Module.finrank ℝ (Maps d d)+1
  let fam (m : ℕ) := Set.range (fun p : stdSimplex ℝ (Fin m) × (Fin m → unitaryGroup (Fin d) ℂ) =>
    ∑ i,p.1.val i • conjMap (p.2 i))
  have eq : MU d = ⋃ j : Fin (L+1), fam j.val := by
    ext F; constructor
    · intro hf
      obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull (hull_mem hf)
      let m := Fintype.card ι
      have bound : m≤L := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      choose u hu using (fun i => hz (Set.mem_range_self i))
      apply Set.mem_iUnion.mpr; refine ⟨⟨m,by omega⟩,?_⟩
      refine ⟨(⟨fun i => w (e i),fun i => (hw _).le,(Equiv.sum_comp e w).trans hs⟩,fun i => u (e i)),?_⟩
      change (∑ i : Fin m, w (e i) • conjMap (u (e i)))=F
      simp only [hu]; exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    · intro hf
      obtain ⟨j,⟨⟨w,hw⟩,u⟩,rfl⟩ := Set.mem_iUnion.mp hf
      exact family_mem w u hw.1 hw.2
  rw [eq]; exact isCompact_iUnion (fun j => family_range j hd)

end DiamondGeometry
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Information100.P60
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace DiamondGeometry
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem trace_abs (X : Mat I) : traceNorm X=(CFC.abs X).trace.re := by
  unfold traceNorm CFC.abs
  rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg _),cfcₙ_eq_cfc]; rfl
theorem continuous_trace_norm : Continuous (traceNorm (ι:=I)) := by
  simp_rw [funext trace_abs]
  exact Complex.continuous_re.comp CFC.continuous_abs.matrix_trace
theorem trace_norm_pos {X : Mat I} (hx : X≠0) : 0<traceNorm X := by
  rw [trace_abs]
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)
  have nz := mt hp.trace_eq_zero_iff.mp (mt CFC.abs_eq_zero_iff.mp hx)
  exact (Complex.pos_iff.mp (lt_of_le_of_ne hp.trace_nonneg (Ne.symm nz))).1

theorem compact_ball : IsCompact {X : Mat I | traceNorm X≤1} := by
  apply (isCompact_closedBall (0:Mat I) 1).of_isClosed_subset (isClosed_le continuous_trace_norm continuous_const)
  intro X h; change traceNorm X≤1 at h; rw [trace_abs] at h
  rw [Metric.mem_closedBall,dist_zero_right,← CFC.norm_abs (a:=X)]
  let A := CFC.abs X
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg A hp.nonneg).mpr
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A=V * diagonal (fun i => (e i:ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i,e i=A.trace.re := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re hp.1.trace_eq_sum_eigenvalues.symm
  have cap i : e i ≤ 1 := ((Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he).trans h
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [diagonal_apply,one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc

private abbrev Big (d : ℕ) := Mat (Fin d × Fin d)
private def score {d} (F : Maps d d) (X : Big d) := traceNorm (idTensorSuperop (R:=Fin d) F X)
private theorem continuous_score (d : ℕ) : Continuous (fun p : Maps d d × Big d => score p.1 p.2) := by
  apply continuous_trace_norm.comp
  apply continuous_matrix; intro i j
  let block (X : Big d) : Mat (Fin d) := X.submatrix (Prod.mk i.1) (Prod.mk j.1)
  have hc : Continuous block := by apply continuous_matrix; intro a b; exact continuous_apply_apply _ _
  change Continuous (fun p : Maps d d × Big d => (p.1 (block p.2)) i.2 j.2)
  exact (continuous_apply_apply _ _).comp (continuous_fst.clm_apply (hc.comp continuous_snd))

private theorem diamond_eq {d} (hd : 0<d) (F : Maps d d) :
    IntrinsicLearning.diamondNorm d hd F.toLinearMap=sSup (score F '' {X | traceNorm X≤1}) := by
  unfold IntrinsicLearning.diamondNorm
  apply congrArg sSup; ext v; constructor
  · rintro ⟨X,h,rfl⟩; exact ⟨X,h,rfl⟩
  · rintro ⟨X,h,rfl⟩; exact ⟨X,h,rfl⟩

theorem diamond_continuous {d} (hd : 0<d) :
    Continuous (fun F : Maps d d => IntrinsicLearning.diamondNorm d hd F.toLinearMap) := by
  simp_rw [diamond_eq hd]; exact compact_ball.continuous_sSup (continuous_score d)

private theorem has_direction {d} (hd : 0<d) {F : Maps d d} (hf : F≠0) :
    ∃ Z : Big d, idTensorSuperop (R:=Fin d) F Z≠0 := by
  obtain ⟨Y,hy⟩ : ∃ Y, F Y≠0 := by
    by_contra! h; exact hf (ContinuousLinearMap.ext h)
  let Z : Big d := fun i j => Y i.2 j.2
  refine ⟨Z,?_⟩
  intro h; apply hy; ext i j
  exact congrArg (fun M : Big d => M (⟨0,hd⟩,i) (⟨0,hd⟩,j)) h

private theorem shrink (Z : Mat I) : ∃ t : ℝ, 0<t ∧ traceNorm ((t:ℂ) • Z)<1 := by
  have cont : Continuous (fun t : ℝ => traceNorm ((t:ℂ) • Z)) :=
    continuous_trace_norm.comp (Complex.continuous_ofReal.smul continuous_const)
  have hz0 : traceNorm (0 : Mat I)=0 := by simp [traceNorm]
  have small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), traceNorm ((t:ℂ) • Z)<1 := by
    apply (cont.continuousAt.continuousWithinAt).eventually_lt continuousWithinAt_const
    simp [hz0]
  have pos_t : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<t := self_mem_nhdsWithin
  exact (pos_t.and small).exists

private theorem score_le {d} (hd : 0<d) (F : Maps d d) (X : Big d) (hx : traceNorm X ≤ 1) :
    score F X ≤ IntrinsicLearning.diamondNorm d hd F.toLinearMap := by
  rw [diamond_eq]
  have hc : Continuous (fun X : Big d => (F,X)) := continuous_const.prodMk continuous_id
  have contF := (continuous_score d).comp hc
  exact le_csSup ((compact_ball (I:=Fin d × Fin d)).image (f:=score F) contF).bddAbove ⟨X,hx,rfl⟩

theorem diamond_pos {d} (hd : 0<d) {F : Maps d d} (hf : F≠0) :
    0 < IntrinsicLearning.diamondNorm d hd F.toLinearMap := by
  obtain ⟨Z,hZ⟩ := has_direction hd hf
  obtain ⟨t,ht,hs⟩ := shrink Z
  let L := idTensorSuperop (R:=Fin d) F.toLinearMap
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have pos : 0<traceNorm (L ((t:ℂ) • Z)) := by
    have lin : L ((t:ℂ) • Z) = (t:ℂ) • L Z := by
      ext i j
      let B := Matrix.of (fun a b : Fin d => Z (i.1,a) (j.1,b))
      change F ((t:ℂ) • B) i.2 j.2 = (t:ℂ) * F B i.2 j.2
      rw [map_smul]; rfl
    rw [lin]
    exact trace_norm_pos (smul_ne_zero ht' hZ)
  exact pos.trans_le (score_le hd F _ hs.le)
end DiamondGeometry
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped Matrix ENNReal Topology
namespace DiamondGeometry

/-- A composite test on independent outputs with alternative acceptance at most
exp(-n r ln 2) gives at least r bits per channel use. The required null error is
uniform over the entire channel family at each repetition count. -/
theorem block_exponent_of_tests {a b d : ℕ} {R : Set (Maps a b)} {N : Maps a b} {r : ℝ}
    (hr : 0 ≤ r)
    (tests : ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      ∃ X : admissible d a 1 .unrestricted, ∃ T : Mat (Fin (m+1) → Reg d b 1),
        IsEffect T ∧ (∀ F ∈ R, effectProb (1-T) (copies (m+1) (output d 1 F X.1)) ≤ ε) ∧
        (0 ≤ effectProb T (copies (m+1) (output d 1 N X.1))) ∧
        effectProb T (copies (m+1) (output d 1 N X.1)) ≤ Real.exp (-(m+1:ℝ)*r*Real.log 2)) :
    ENNReal.ofReal r ≤ blockExponent d R N 1 .unrestricted := by
  unfold blockExponent operational
  apply le_liminf_of_le (by isBoundedDefault)
  apply eventually_nhdsWithin_of_forall
  intro ε hε
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [tests ε hε] with m h
  obtain ⟨X,T,hT,hnull,hpos,hp⟩ := h
  unfold blockRate
  rw [one_mul]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr
  apply le_iSup_of_le X
  unfold testingBits
  apply le_iSup_of_le ⟨T,hT,by rintro _ ⟨F,hF,rfl⟩; exact hnull F hF⟩
  · split_ifs with hz
    · exact le_top
    · have logBound := Real.log_le_log (lt_of_le_of_ne hpos (Ne.symm hz)) hp
      rw [Real.log_exp] at logBound
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hr]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.logb, le_neg, div_le_iff₀ (Real.log_pos (by norm_num))]
      push_cast
      linarith only [logBound]

end DiamondGeometry
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace DiamondGeometry
variable {d : ℕ}

theorem hull_eq : MU d = convexHull ℝ (Set.range (conjMap (d:=d))) := by
  classical
  apply Set.Subset.antisymm (fun _ h => hull_mem h)
  intro F hf
  obtain ⟨ι,_,w,z,hw,hs,hz,eq⟩ := mem_convexHull_iff_exists_fintype.mp hf
  choose u hu using hz
  let e := (Fintype.equivFin ι).symm
  have mem := family_mem (fun j => w (e j)) (fun j => u (e j))
    (fun j => hw (e j)) ((Equiv.sum_comp e w).trans hs)
  simp only [hu] at mem
  rwa [(Equiv.sum_comp e (fun i => w i • z i)),eq] at mem

theorem nonempty_MU : (MU d).Nonempty :=
  ⟨_,family_mem (fun _ : Fin 1 => 1) (fun _ => (1:unitaryGroup (Fin d) ℂ))
      (fun _ => by norm_num) (by simp)⟩

theorem mixed_setting (hd : 0<d) (N : Maps d d) (hN : IsChannel N) (hn : N ∉ MU d) :
    Setting (MU d) N :=
  ⟨hd,hd,nonempty_MU,(compact_MU d hd).isClosed,hull_eq ▸ convex_convexHull _ _,
    fun _ h => h.1,hN,hn⟩

theorem nearest (hd : 0<d) (N : Maps d d) :
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap-N.toLinearMap) = diamondDistance d hd N := by
  let f (F : Maps d d) := IntrinsicLearning.diamondNorm d hd (F-N).toLinearMap
  have cf : Continuous f := (diamond_continuous hd).comp (continuous_id.sub continuous_const)
  have dist : diamondDistance d hd N = sInf (f '' MU d) := by
    unfold diamondDistance
    apply congrArg sInf
    ext v; constructor <;> rintro ⟨F,hF,rfl⟩ <;> exact ⟨F,hF,rfl⟩
  obtain ⟨F,hF,e⟩ := (compact_MU d hd).exists_sInf_image_eq nonempty_MU cf.continuousOn
  exact ⟨F,hF,e.symm.trans dist.symm⟩

theorem distance_positive (hd : 0<d) (N : Maps d d) (hn : N ∉ MU d) :
    0 < diamondDistance d hd N := by
  obtain ⟨F,hF,e⟩ := nearest hd N
  have ne : F ≠ N := fun eq => hn (eq ▸ hF)
  rw [← e]
  exact diamond_pos hd (F:=F-N) (sub_ne_zero.mpr ne)

/-- A common probe must give the lower bound simultaneously for every mixed-unitary null. -/
theorem diamond_lower_bound_of_probe (hd : 0<d) (N : Maps d d) (hn : N ∉ MU d)
    (stein : finiteValue d (MU d) N 1 .unrestricted ≤ blockExponent d (MU d) N 1 .unrestricted)
    (probe : ∃ X : admissible d d 1 .unrestricted, ∀ F ∈ MU d,
      ENNReal.ofReal ((diamondDistance d hd N)^2 / (2 * Real.log 2)) ≤
        relativeBits (output d 1 F X.1) (output d 1 N X.1)) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap-N.toLinearMap) = diamondDistance d hd N := by
  dsimp only
  obtain ⟨X,hX⟩ := probe
  refine ⟨div_pos (pow_pos (distance_positive hd N hn) _) (mul_pos (by norm_num) (Real.log_pos (by norm_num))),?_,nearest hd N⟩
  apply le_trans _ stein
  unfold finiteValue
  apply le_iSup_of_le X
  simpa using (le_iInf (fun F : MU d => hX F.1 F.2))

end DiamondGeometry
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped Matrix ENNReal Topology
namespace DiamondGeometry

/-- Finite-block sufficient condition for the exact mission conclusion. The exponent
r is measured in bits per use. -/
theorem diamond_lower_bound_of_tests {d : ℕ} (hd : 0 < d) (N : Maps d d) (hn : N ∉ MU d)
    (tests : ∀ r ∈ Set.Ioo 0 ((diamondDistance d hd N)^2 / (2 * Real.log 2)),
      ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      ∃ X : admissible d d 1 .unrestricted, ∃ T : Mat (Fin (m+1) → Reg d d 1),
        IsEffect T ∧ (∀ F ∈ MU d, effectProb (1-T) (copies (m+1) (output d 1 F X.1)) ≤ ε) ∧
        0 ≤ effectProb T (copies (m+1) (output d 1 N X.1)) ∧
        effectProb T (copies (m+1) (output d 1 N X.1)) ≤ Real.exp (-(m+1:ℝ)*r*Real.log 2)) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap - N.toLinearMap) = diamondDistance d hd N := by
  let c := (diamondDistance d hd N)^2 / (2 * Real.log 2)
  have hc : 0 < c := div_pos (pow_pos (distance_positive hd N hn) _) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  refine ⟨hc,?_,nearest hd N⟩
  have conv : Tendsto ENNReal.ofReal (𝓝[<] c) (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
  apply le_of_tendsto conv
  have pos : ∀ᶠ r : ℝ in 𝓝[<] c, 0<r := (eventually_gt_nhds hc).filter_mono nhdsWithin_le_nhds
  have upper : ∀ᶠ r : ℝ in 𝓝[<] c, r<c := self_mem_nhdsWithin
  exact (pos.and upper).mono (fun r h => block_exponent_of_tests h.1.le (tests r h))

end DiamondGeometry
end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

section
variable (tests : ∀ (d : ℕ) (hd : 0 < d) (N : Maps d d), IsChannel N → N ∉ MU d →
  ∀ r ∈ Set.Ioo 0 ((diamondDistance d hd N)^2 / (2 * Real.log 2)),
      ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      ∃ X : admissible d d 1 .unrestricted, ∃ T : Mat (Fin (m+1) → Reg d d 1),
        IsEffect T ∧ (∀ F ∈ MU d, effectProb (1-T) (copies (m+1) (output d 1 F X.1)) ≤ ε) ∧
        0 ≤ effectProb T (copies (m+1) (output d 1 N X.1)) ∧
        effectProb T (copies (m+1) (output d 1 N X.1)) ≤ Real.exp (-(m+1:ℝ)*r*Real.log 2))
include tests in
/-- arxiv-2609.40355v1, PDF p.31, Theorem 7, Eq.(126); square outside the minimum. -/
theorem _root_.DiamondGeometry.exact_target_of_finite_tests (d : ℕ) (hd : 0 < d) (N : Maps d d)
    (hN : IsChannel N) (hn : N ∉ MU d) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ Phi ∈ MU d, IntrinsicLearning.diamondNorm d hd (Phi.toLinearMap - N.toLinearMap) = diamondDistance d hd N := DiamondGeometry.diamond_lower_bound_of_tests hd N hn (tests d hd N hN hn)
end

end QAlgorithms.Papers.Independent.Information100.P60

end



noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace RepeatedMeasurement
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
private def tensor (A : Fin n → Mat I) : Mat (Fin n → I) :=
  fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_pos (A : Fin n → Mat I) (h : ∀ i,(A i).PosSemidef) :
    (tensor A).PosSemidef := by
  let C i := CFC.sqrt (A i)
  have ch i : (C i)ᴴ=C i := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc i : C i*(C i)ᴴ=A i := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (h i).nonneg
  have eq : tensor C*(tensor C)ᴴ=tensor A := by
    ext x y
    change (∑ z : Fin n → I,(∏ i,C i (x i) (z i))*star (∏ i,C i (y i) (z i)))=∏ i,A i (x i) (y i)
    simp only [← cc,star_prod,← Finset.prod_mul_distrib,Matrix.mul_apply,conjTranspose_apply,Fintype.prod_sum]
  exact eq ▸ posSemidef_self_mul_conjTranspose _

private def bit (E : Mat I) (b : Bool) := if b then E else 1-E
def event (E : Mat I) (S : Finset (Fin n → Bool)) : Mat (Fin n → I) :=
  ∑ b ∈ S, tensor (fun i => bit E (b i))

private theorem event_total (E : Mat I) : event (n:=n) E Finset.univ=1 := by
  ext x y
  simp only [event, Matrix.sum_apply, tensor]
  rw [← Fintype.prod_sum (fun i b => bit E b (x i) (y i))]
  have hb i : (∑ b,bit E b (x i) (y i)) = (1:Mat I) (x i) (y i) := by simp [Fintype.sum_bool,bit, Matrix.sub_apply]
  simp only [hb,Matrix.one_apply,Fintype.prod_boole, funext_iff] <;> split_ifs <;> simp_all

theorem complement (E : Mat I) (S : Finset (Fin n → Bool)) :
    1-event E S=event E Sᶜ := by
  have eq := Finset.sum_add_sum_compl S (fun b => tensor (fun i => bit E (b i)))
  change event E S + event E Sᶜ=event E Finset.univ at eq
  rw [event_total] at eq
  exact sub_eq_of_eq_add (eq.symm.trans (add_comm _ _))

theorem isEffect_event {E : Mat I} (he : IsEffect E) (S : Finset (Fin n → Bool)) :
    IsEffect (event E S) := by
  have pos (D : Finset (Fin n → Bool)) : (event E D).PosSemidef := by
    apply posSemidef_sum; intro b _
    apply tensor_pos; intro i; cases b i <;> simp [bit,he.1,he.2]
  exact ⟨pos S,complement E S ▸ pos Sᶜ⟩

private theorem tensor_trace (A : Fin n → Mat I) (ρ : Mat I) :
    (tensor A * copies n ρ).trace=∏ i,(A i*ρ).trace := by
  change (∑ x : Fin n → I, ∑ y : Fin n → I,(∏ i,A i (x i) (y i))*(∏ i,ρ (y i) (x i)))=_
  simp only [← Finset.prod_mul_distrib,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  let f (i : Fin n) (u v : I) := A i u v * ρ v u
  have inner (x : Fin n → I) := Fintype.prod_sum (fun i v => f i (x i) v)
  calc
    _ = ∑ x : Fin n → I, ∏ i, ∑ v, f i (x i) v := Finset.sum_congr rfl (fun x _ => (inner x).symm)
    _ = _ := (Fintype.prod_sum (fun i u => ∑ v, f i u v)).symm

private theorem trace_real {E ρ : Mat I} (h : E.IsHermitian) (k : ρ.IsHermitian) :
    (effectProb E ρ : ℂ)=(E*ρ).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (E*ρ).trace=_
  rw [← trace_conjTranspose,conjTranspose_mul,h.eq,k.eq,trace_mul_comm]

def weight (p : ℝ) (S : Finset (Fin n → Bool)) : ℝ :=
  ∑ b ∈ S, ∏ i, if b i then p else 1-p

theorem probability_event {E ρ : Mat I} (he : IsEffect E) (hρ : IsDensityMatrix ρ)
    (S : Finset (Fin n → Bool)) :
    effectProb (event E S) (copies n ρ)=weight (effectProb E ρ) S := by
  have single (b : Bool) : (bit E b * ρ).trace = ((if b then effectProb E ρ else 1-effectProb E ρ : ℝ):ℂ) := by
    cases b
    · simp only [bit,Bool.false_eq_true,ite_false,Complex.ofReal_sub,Complex.ofReal_one, Matrix.sub_mul,one_mul,trace_sub,hρ.2,trace_real he.1.1 hρ.1.1]
    · exact (trace_real he.1.1 hρ.1.1).symm
  simp only [effectProb,event,Matrix.sum_mul,trace_sum,tensor_trace,single,← Complex.ofReal_prod,
    Complex.re_sum,Complex.ofReal_re,weight]
end RepeatedMeasurement
end

noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace RepeatedMeasurement
private def val (b : Bool) : ℝ := if b then 1 else 0
private def mass (p : ℝ) (b : Bool) := if b then p else 1-p
def count {n} (b : Fin n → Bool) : ℝ := ∑ i,val (b i)

private theorem one_mgf {p : ℝ} (hp : p ∈ Set.Icc 0 1) (s : ℝ) :
    (∑ b : Bool, mass p b * exp (s*(val b-p))) ≤ exp (s^2/8) := by
  let u : unitInterval := ⟨p,hp⟩
  let μ := bernoulliMeasure true false u
  have hm : AEMeasurable val μ := (measurable_of_finite val).aemeasurable
  have hb : ∀ᵐ b ∂μ, val b ∈ Set.Icc 0 1 := ae_of_all _ (fun b => by cases b <;> norm_num [val])
  have mean : ∫ b, val b ∂μ=p := by rw [integral_bernoulliMeasure]; simp [val,u]
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le s
  rw [mean,mgf,integral_bernoulliMeasure] at h
  norm_num [val,u,smul_eq_mul] at h
  simpa [show (2:ℝ)⁻¹ * 4⁻¹ = 8⁻¹ from by norm_num,mass,val,add_comm,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h

private theorem tilted {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (s : ℝ) :
    (∑ b : Fin n → Bool,(∏ i,mass p (b i))*exp (s*(count b-n*p))) ≤ exp (n*s^2/8) := by
  let f b := mass p b * exp (s*(val b-p))
  have fact (b : Fin n → Bool) : (∏ i,mass p (b i))*exp (s*(count b-n*p))=∏ i,f (b i) := by
    have eq : s*(count b-n*p)=∑ i,s*(val (b i)-p) := by simp [count, ← Finset.mul_sum,Finset.sum_sub_distrib]
    rw [eq,Real.exp_sum,← Finset.prod_mul_distrib]
  simp_rw [fact]; rw [← Fintype.prod_sum (fun (_ : Fin n) b => f b),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have nn : 0≤∑ b,f b := Finset.sum_nonneg (fun b _ => mul_nonneg (by cases b <;> simp [mass,hp.1,sub_nonneg.mpr hp.2]) (exp_pos _).le)
  refine (pow_le_pow_left₀ nn (one_mgf hp s) n).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- A weighted counting bound for any event whose signed deviation exceeds u. -/
theorem deviation {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (S : Finset (Fin n → Bool))
    (s u : ℝ) (h : ∀ b ∈ S, u ≤ s*(count b-n*p)) :
    weight p S ≤ exp (n*s^2/8-u) := by
  rw [Real.exp_sub,le_div_iff₀ (exp_pos u)]
  unfold weight
  rw [Finset.sum_mul]
  have nn (b : Fin n → Bool) : 0 ≤ ∏ i,mass p (b i) :=
    Finset.prod_nonneg (fun i _ => by cases b i <;> simp [mass,hp.1,sub_nonneg.mpr hp.2])
  calc
    _ ≤ ∑ b ∈ S,(∏ i,mass p (b i))*exp (s*(count b-n*p)) :=
      Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h b hb)) (nn b))
    _ ≤ _ := (Finset.sum_le_univ_sum_of_nonneg (fun b => mul_nonneg (nn b) (exp_pos _).le)).trans (tilted hp s)

theorem upper_tail {n : ℕ} {p g : ℝ} (hp : p ∈ Set.Icc 0 1) (hg : 0≤g)
    (S : Finset (Fin n → Bool)) (hs : ∀ b ∈ S, n*(p+g) ≤ count b) :
    weight p S ≤ exp (-2*n*g^2) := by
  apply (deviation hp S (4*g) (4*n*g^2) ?_).trans_eq
  · congr 1; ring
  · intro b hb; nlinarith [mul_nonneg hg (sub_nonneg.mpr (hs b hb))]

theorem lower_tail {n : ℕ} {p g : ℝ} (hp : p ∈ Set.Icc 0 1) (hg : 0≤g)
    (S : Finset (Fin n → Bool)) (hs : ∀ b ∈ S, count b ≤ n*(p-g)) :
    weight p S ≤ exp (-2*n*g^2) := by
  apply (deviation hp S (-4*g) (4*n*g^2) ?_).trans_eq
  · congr 1; ring
  · intro b hb; nlinarith [mul_nonneg hg (sub_nonneg.mpr (hs b hb))]
end RepeatedMeasurement
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace RepeatedMeasurement
private theorem prob_nonneg {I : Type*} [Fintype I] [DecidableEq I] {A B : Mat I}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0≤effectProb A B := by
  unfold effectProb
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1

private theorem prob_interval {I : Type*} [Fintype I] [DecidableEq I] {E ρ : Mat I}
    (he : IsEffect E) (hρ : IsDensityMatrix ρ) : effectProb E ρ ∈ Set.Icc 0 1 := by
  refine ⟨prob_nonneg he.1 hρ.1,?_⟩
  have h := prob_nonneg he.2 hρ.1
  simpa [effectProb,Matrix.sub_mul,trace_sub,hρ.2] using h

/-- A single reference-assisted tester with uniform probability gap δ/2 suffices. -/
theorem diamond_of_common_tester {d : ℕ} (hd : 0<d) (N : Maps d d) (hn : N ∉ MU d)
    (X : admissible d d 1 .unrestricted) (E : Mat (Reg d d 1)) (he : IsEffect E)
    (alt : IsDensityMatrix (output d 1 N X.1))
    (null : ∀ F ∈ MU d, IsDensityMatrix (output d 1 F X.1))
    (gap : ∀ F ∈ MU d, effectProb E (output d 1 N X.1) + diamondDistance d hd N/2 ≤
      effectProb E (output d 1 F X.1)) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap-N.toLinearMap)=diamondDistance d hd N := by
  classical
  apply DiamondGeometry.diamond_lower_bound_of_tests hd N hn
  intro r hr ε hε
  let δ := diamondDistance d hd N
  have hδ : 0<δ := DiamondGeometry.distance_positive hd N hn
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hr0 := hr.1
  have hr1 := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hl)).mp hr.2
  let t := Real.sqrt (r*Real.log 2/2)
  have ht : 0≤t := Real.sqrt_nonneg _
  have ts : t^2=r*Real.log 2/2 := Real.sq_sqrt (by positivity)
  let g := δ/2-t
  have hg : 0<g := by
    apply sub_pos.mpr; apply (Real.sqrt_lt' (by positivity : 0<δ/2)).mpr
    change r*(2*Real.log 2)<δ^2 at hr1
    linarith
  let p := effectProb E (output d 1 N X.1)
  obtain ⟨k,hk⟩ := exists_nat_gt (-Real.log ε / (2*g^2))
  filter_upwards [eventually_ge_atTop k] with m hm
  let S := Finset.univ.filter (fun b : Fin (m+1) → Bool => ((m+1:ℕ):ℝ)*(p+t) ≤ count b)
  refine ⟨X,event E S,isEffect_event he S,?_,?_,?_⟩
  · intro F hF
    rw [complement,probability_event he (null F hF)]
    apply (lower_tail (prob_interval he (null F hF)) hg.le Sᶜ ?_).trans
    · apply (Real.le_log_iff_exp_le hε.1).mp
      have big : -Real.log ε/(2*g^2) ≤ ((m+1:ℕ):ℝ) := hk.le.trans (by exact_mod_cast (show k ≤ m+1 from by omega))
      have := (div_le_iff₀ (by positivity : 0<2*g^2)).mp big
      linarith
    · intro b hb
      have rej : count b < ((m+1:ℕ):ℝ)*(p+t) := by simpa [S] using hb
      have low : p+t ≤ effectProb E (output d 1 F X.1)-g := by
        have := gap F hF; dsimp [p,g,δ]; linarith
      exact rej.le.trans (mul_le_mul_of_nonneg_left low (by positivity))
  · rw [probability_event he alt]
    have hp := prob_interval he alt
    apply Finset.sum_nonneg; intro b _
    apply Finset.prod_nonneg; intro i _; split <;> linarith [hp.1,hp.2]
  · rw [probability_event he alt]
    apply (upper_tail (prob_interval he alt) ht S (fun b hb => (Finset.mem_filter.mp hb).2)).trans_eq
    congr 1
    rw [ts]; push_cast; ring
end RepeatedMeasurement
end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Kronecker Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChannelOutputs
variable {I O K R : Type*} [Fintype I] [Fintype O] [Fintype K] [Fintype R]
  [DecidableEq I] [DecidableEq O] [DecidableEq R]
private theorem kraus_density (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) (X : Mat I)
    (hx : IsDensityMatrix X) : IsDensityMatrix (krausApply A X) := by
  refine ⟨posSemidef_sum _ (fun j _ => hx.1.mul_mul_conjTranspose_same (A j)),?_⟩
  simp only [krausApply,trace_sum]
  simp only [fun j => trace_mul_cycle (A j) X (A j)ᴴ]
  rw [← trace_sum,← Matrix.sum_mul]
  rw [show ∑ j,(A j)ᴴ*A j=1 from ha, one_mul,hx.2]

private def lift (A : Matrix O I ℂ) : Matrix (R × O) (R × I) ℂ := (1 : Mat R) ⊗ₖ A
private theorem lift_normalized (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) :
    IsKrausFamily (fun j => lift (R:=R) (A j)) := by
  unfold IsKrausFamily lift
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]
  let L := kroneckerBilinear (R:=ℂ) (α:=ℂ) (l:=R) (m:=R) (n:=I) (p:=I)
  change (∑ j, L (1:Mat R) ((A j)ᴴ*A j))=1
  rw [← map_sum,show ∑ j,(A j)ᴴ*A j=1 from ha]
  exact one_kronecker_one

private theorem lift_apply (A : K → Matrix O I ℂ) (X : Mat (R × I)) :
    idTensorSuperop (krausApply A) X=krausApply (fun j => lift (R:=R) (A j)) X := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  simp [lift,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,kronecker_apply,
    conjTranspose_apply,Matrix.of_apply,ite_mul,mul_ite,apply_ite,Finset.mul_sum,
    Finset.sum_ite_irrel]

private def prodK {k} (A : K → Matrix O I ℂ) (v : Fin k → K) :
    Matrix (Fin k → O) (Fin k → I) ℂ := fun x y => ∏ i,A (v i) (x i) (y i)

private theorem prod_normalized {k : ℕ} (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) :
    IsKrausFamily (prodK (k:=k) A) := by
  classical
  ext x y
  let f i u z := star (A u z (x i)) * A u z (y i)
  have eq i : (∑ u,∑ z,f i u z) = (1:Mat I) (x i) (y i) := by
    exact (congrArg (fun M : Mat I => M (x i) (y i)) ha) |> fun h => by
      simpa [f,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply] using h
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,prodK,star_prod,← Finset.prod_mul_distrib]
  have inner (v : Fin k → K) := Fintype.prod_sum (fun i z => f i (v i) z)
  calc
    _ = ∑ v : Fin k → K, ∏ i, ∑ z,f i (v i) z := Finset.sum_congr rfl (fun v _ => (inner v).symm)
    _ = ∏ i,∑ u,∑ z,f i u z := (Fintype.prod_sum (fun i u => ∑ z,f i u z)).symm
    _ = _ := by simp only [eq,Matrix.one_apply,Fintype.prod_boole,funext_iff]; split_ifs <;> simp_all

private theorem prod_apply {k : ℕ} (A : K → Matrix O I ℂ) (X : Mat (Fin k → I)) :
    piSuperop (fun _ : Fin k => krausApply A) X = krausApply (prodK A) X := by
  classical
  have coeff (a b : I) (p q : O) :
      krausApply A (Matrix.single a b 1) p q=∑ j,A j p a * star (A j q b) := by
    simp only [krausApply,Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_apply,Finset.sum_eq_single b]
    · simp [conjTranspose_apply]
    · intro t _ ht; rw [mul_single_apply_of_ne (1:ℂ) a b p t ht (A j)]; simp
    · simp
  ext y z
  change (∑ x : Fin k → I,∑ w : Fin k → I,X x w * ∏ i,krausApply A (Matrix.single (x i) (w i) 1) (y i) (z i))=_
  simp only [coeff]
  simp only [krausApply,Matrix.sum_apply,Matrix.mul_apply,prodK,conjTranspose_apply,star_prod,Finset.sum_mul]
  let f (x w : Fin k → I) (v : Fin k → K) := X x w * ((∏ i,A (v i) (y i) (x i)) * ∏ i,star (A (v i) (z i) (w i)))
  have expand (x w : Fin k → I) :
      X x w * (∏ i,∑ j,A j (y i) (x i) * star (A j (z i) (w i)))=∑ v,f x w v := by
    rw [Fintype.prod_sum,Finset.mul_sum]; simp only [f,Finset.prod_mul_distrib]
  simp_rw [expand]
  calc
    _ = ∑ x : Fin k → I, ∑ v : Fin k → K, ∑ w : Fin k → I,f x w v :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro x _
  unfold f; ring

theorem output_density {a b : ℕ} (r k : ℕ) (F : Maps a b) (hF : IsChannel F)
    (X : Mat (Reg r a k)) (hX : IsDensityMatrix X) : IsDensityMatrix (output r k F X) := by
  obtain ⟨m,A,hA,h⟩ := hF
  unfold output
  have eq : (F : Superop (Fin a) (Fin b))=krausApply A := funext h
  rw [eq]
  have eq' : piSuperop (fun _ : Fin k => krausApply A)=krausApply (prodK A) := funext (prod_apply A)
  rw [eq',lift_apply]
  exact kraus_density _ (lift_normalized _ (prod_normalized A hA)) _ hX
end ChannelOutputs
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator ENNReal
namespace ChannelOutputs

/-- Real linear response of one probe and one effect, including at non-channel maps. -/
def response {a b r : ℕ} (X : Mat (Reg r a 1)) (E : Mat (Reg r b 1)) : Maps a b →L[ℝ] ℝ := by
  let L : Maps a b →ₗ[ℝ] ℝ := {
    toFun := fun F => effectProb E (output r 1 F X)
    map_add' := by
      intro F G
      have eq : output r 1 (F+G) X = output r 1 F X + output r 1 G X := by
        ext u v
        simp [output,idTensorSuperop,piSuperop,Fin.prod_univ_one,Matrix.add_apply,
          mul_add,Finset.sum_add_distrib]
      simp [effectProb,eq,Matrix.mul_add,trace_add]
    map_smul' := by
      intro t F
      have eq : output r 1 (t • F) X = (t:ℂ) • output r 1 F X := by
        ext u v
        simp [output,idTensorSuperop,piSuperop,Fin.prod_univ_one,Matrix.smul_apply,
          Complex.real_smul,Finset.mul_sum,mul_left_comm]
      simp [effectProb,eq,Matrix.mul_smul,trace_smul,Complex.re_ofReal_mul] }
  exact L.toContinuousLinearMap

theorem response_apply {a b r : ℕ} (X : Mat (Reg r a 1)) (E : Mat (Reg r b 1)) (F : Maps a b) :
    response X E F=effectProb E (output r 1 F X) := rfl

/-- For a compact convex channel set, pointwise strict separation by one-use testers
implies uniform strict separation by a finite random choice of those same testers. -/
theorem uniform_mixture {a b r : ℕ} {K : Set (Maps a b)} (hc : IsCompact K)
    (hv : Convex ℝ K) (hn : K.Nonempty) (N : Maps a b) (g : ℝ)
    (pairwise : ∀ F ∈ K, ∃ X : admissible r a 1 .unrestricted, ∃ E : Mat (Reg r b 1),
      IsEffect E ∧ g < effectProb E (output r 1 F X.val)-effectProb E (output r 1 N X.val)) :
    ∃ (m : ℕ) (w : stdSimplex ℝ (Fin m)) (X : Fin m → admissible r a 1 .unrestricted)
        (E : Fin m → Mat (Reg r b 1)), (∀ i, IsEffect (E i)) ∧ ∀ F ∈ K,
      g < ∑ i,w.val i * (effectProb (E i) (output r 1 F (X i).val)-effectProb (E i) (output r 1 N (X i).val)) := by
  classical
  let T := (admissible r a 1 .unrestricted) × {E : Mat (Reg r b 1) // IsEffect E}
  let L (u : T) := response u.1.val u.2.val
  let U (u : T) := {F : Maps a b | g < L u F-L u N}
  obtain ⟨D,hD⟩ := hc.elim_finite_subcover U (fun u => isOpen_lt continuous_const ((L u).continuous.sub continuous_const)) (by
    intro F hF
    obtain ⟨X,E,hE,h⟩ := pairwise F hF
    exact Set.mem_iUnion.mpr ⟨(X,⟨E,hE⟩),h⟩)
  have hits (F) (hF : F ∈ K) : ∃ i : D, g < L i.val F-L i.val N := by
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (hD hF)
    obtain ⟨huD,h⟩ := Set.mem_iUnion.mp hu
    exact ⟨⟨u,huD⟩,h⟩
  obtain ⟨F₀,h₀⟩ := hn
  obtain ⟨i₀,_⟩ := hits F₀ h₀
  let lin (w : D → ℝ) := ∑ i,w i • L i.val
  let f (F : Maps a b) (w : D → ℝ) := lin w F-lin w N
  have fw F w : f F w = ∑ i,w i * (L i.val F-L i.val N) := by simp [f,lin,mul_sub,Finset.sum_sub_distrib]
  let dual (F : Maps a b) : (D → ℝ) →ₗ[ℝ] ℝ := ∑ i,(L i.val F-L i.val N) • LinearMap.proj i
  have deq F : (fun w => f F w)=dual F := by ext w; rw [fw]; simp [dual,mul_comm]
  let W := stdSimplex ℝ D
  have cv : Convex ℝ W := convex_stdSimplex _ _
  obtain ⟨F,hF,w,hw,sad⟩ := Sion.exists_isSaddlePointOn (f:=f) ⟨F₀,h₀⟩ hv hc
    (fun w _ => ((lin w).continuous.sub continuous_const).lowerSemicontinuous.lowerSemicontinuousOn K)
    (fun w _ => by
      apply ConvexOn.quasiconvexOn
      refine ⟨hv,?_⟩
      intro x _ y _ u v _ _ huv
      simp only [f,map_add,map_smul,smul_eq_mul]
      apply le_of_eq
      linear_combination (lin w N) * huv)
    cv ⟨_,single_mem_stdSimplex ℝ i₀⟩ (isCompact_stdSimplex ℝ D)
    (fun F _ => by rw [deq]; exact (dual F).continuous_of_finiteDimensional.upperSemicontinuous.upperSemicontinuousOn W)
    (fun F _ => by rw [deq]; exact ((dual F).concaveOn cv).quasiconcaveOn)
  obtain ⟨i,hi⟩ := hits F hF
  let e := (Fintype.equivFin D).symm
  refine ⟨_,⟨fun j => w (e j),fun j => hw.1 _,(Equiv.sum_comp e w).trans hw.2⟩,
    fun j => (e j).val.1,fun j => (e j).val.2.val,fun j => (e j).val.2.property,?_⟩
  intro G hG
  have step := sad G hG (Pi.single i 1) (single_mem_stdSimplex ℝ i)
  rw [fw,fw] at step
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] at step
  exact (hi.trans_le step).trans_eq (Equiv.sum_comp e (fun j => w j * (L j.val G-L j.val N))).symm

theorem diamond_of_gap {d : ℕ} (hd : 0<d) (N : Maps d d) (hN : IsChannel N) (hn : N ∉ MU d)
    (X : admissible d d 1 .unrestricted) (E : Mat (Reg d d 1)) (he : IsEffect E)
    (gap : ∀ F ∈ MU d, effectProb E (output d 1 N X.1) + diamondDistance d hd N/2 ≤
      effectProb E (output d 1 F X.1)) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap-N.toLinearMap)=diamondDistance d hd N :=
  RepeatedMeasurement.diamond_of_common_tester hd N hn X E he
    (output_density d 1 N hN _ X.property.1)
    (fun F hF => output_density d 1 F hF.1 _ X.property.1) gap
end ChannelOutputs
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ChannelOutputs
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem compact_states : IsCompact {X : Mat I | IsDensityMatrix X} := by
  apply DiamondGeometry.compact_ball.of_isClosed_subset
  · change IsClosed ({A : Mat I | A.PosSemidef} ∩ {A | A.trace=1})
    have eq : {A : Mat I | A.PosSemidef}=Set.Ici 0 := by ext; exact Matrix.nonneg_iff_posSemidef.symm
    rw [eq]; exact isClosed_Ici.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  · intro X hx
    change traceNorm X≤1
    have eq : traceNorm X=(CFC.abs X).trace.re := by
      unfold traceNorm CFC.abs
      rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg _),cfcₙ_eq_cfc]; rfl
    rw [eq,CFC.abs_of_nonneg _ hx.1.nonneg,hx.2]; norm_num

private theorem compact_effects : IsCompact {X : Mat I | IsEffect X} := by
  have eq : {X : Mat I | IsEffect X}=Set.Icc 0 1 := by
    ext X; exact and_congr Matrix.nonneg_iff_posSemidef.symm Matrix.le_iff.symm
  rw [eq]
  apply (isCompact_closedBall (0:Mat I) 1).of_isClosed_subset isClosed_Icc
  intro X hx; rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg X hx.1).mpr hx.2

private theorem cont_output {a b r k : ℕ} (F : Maps a b) : Continuous (output r k F) := by
  apply continuous_matrix; intro i j
  unfold output idTensorSuperop piSuperop
  simp only [Matrix.of_apply]
  apply continuous_finsetSum; intro x _
  apply continuous_finsetSum; intro y _
  exact (continuous_apply_apply _ _).mul continuous_const

abbrev Tester (r a b : ℕ) :=
  admissible r a 1 .unrestricted × {E : Mat (Reg r b 1) // IsEffect E}

def gain {a b r} (F N : Maps a b) (z : Tester r a b) :=
  effectProb z.2.val (output r 1 F z.1.val)-effectProb z.2.val (output r 1 N z.1.val)

theorem closed_gaps {a b r : ℕ} (K : Set (Maps a b)) (N : Maps a b) :
    IsClosed {g : ℝ | ∃ z : Tester r a b, ∀ F ∈ K,g ≤ gain F N z} := by
  have eq : admissible r a 1 .unrestricted={X | IsDensityMatrix X} := by ext X; simp [admissible]
  letI : CompactSpace (admissible r a 1 .unrestricted) := isCompact_iff_compactSpace.mp (eq ▸ compact_states)
  letI : CompactSpace {E : Mat (Reg r b 1) // IsEffect E} := isCompact_iff_compactSpace.mp compact_effects
  let Z := Tester r a b
  have cont (F : Maps a b) : Continuous (fun z : Z => effectProb z.2.val (output r 1 F z.1.val)) :=
    Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_snd).mul
      ((cont_output F).comp (continuous_subtype_val.comp continuous_fst))).matrix_trace
  let S := {p : ℝ × Z | ∀ F ∈ K,p.1 ≤ gain F N p.2}
  have cl : IsClosed S := by
    have eqS : S = ⋂ F : K, {p : ℝ × Z | p.1 ≤ gain F.val N p.2} := by
      ext p; simp [S,Set.mem_iInter,Subtype.forall]
    rw [eqS]
    exact isClosed_iInter (fun F => isClosed_le continuous_fst (((cont F.val).sub (cont N)).comp continuous_snd))
  have imageEq : Prod.fst '' S={g : ℝ | ∃ z : Z, ∀ F ∈ K,g ≤ gain F N z} := by
    ext g; constructor
    · rintro ⟨⟨_,z⟩,h,rfl⟩; exact ⟨z,h⟩
    · rintro ⟨z,h⟩; exact ⟨(g,z),h,rfl⟩
  rw [← imageEq]; exact isClosedMap_fst_of_compactSpace _ cl

/-- Only individual channel discrimination and physical realization of a randomized
tester are premises. The finite minimax step and the endpoint are both checked. -/
theorem diamond_of_pairwise_and_realization {d : ℕ} (hd : 0<d) (N : Maps d d)
    (hN : IsChannel N) (hn : N ∉ MU d)
    (pairwise : ∀ F ∈ MU d, ∃ z : Tester d d d, diamondDistance d hd N/2 ≤ gain F N z)
    (realize : ∀ (m : ℕ) (w : stdSimplex ℝ (Fin m)) (z : Fin m → Tester d d d),
      ∃ u : Tester d d d, ∀ F ∈ MU d, (∑ i,w.val i * gain F N (z i)) ≤ gain F N u) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap-N.toLinearMap)=diamondDistance d hd N := by
  let c := diamondDistance d hd N/2
  let S := {g : ℝ | ∃ z : Tester d d d, ∀ F ∈ MU d,g ≤ gain F N z}
  have sub : Set.Iio c ⊆ S := by
    intro g hg
    obtain ⟨m,w,X,E,he,uniform⟩ := uniform_mixture (r:=d) (DiamondGeometry.compact_MU d hd)
      (DiamondGeometry.hull_eq ▸ convex_convexHull _ _) DiamondGeometry.nonempty_MU N g (by
        intro F hF
        obtain ⟨z,hz⟩ := pairwise F hF
        exact ⟨z.1,z.2.val,z.2.property,lt_of_lt_of_le hg hz⟩)
    obtain ⟨u,hu⟩ := realize m w (fun i => (X i,⟨E i,he i⟩))
    exact ⟨u,fun F hF => (uniform F hF).le.trans (hu F hF)⟩
  have endpoint := closure_minimal sub (closed_gaps (r:=d) (MU d) N)
  rw [closure_Iio] at endpoint
  obtain ⟨z,hz⟩ := endpoint (show c ∈ Set.Iic c from Set.mem_Iic.mpr (le_refl c))
  apply diamond_of_gap hd N hN hn z.1 z.2.val z.2.property
  intro F hF
  have h := hz F hF; unfold gain at h; dsimp [c] at h; linarith
end ChannelOutputs
end

noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PartialTraceFidelity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private theorem proj_le {P : Matrix I I ℂ} (hp : Pᴴ=P) (pp : P*P=P) : P≤1 := by
  apply Matrix.le_iff.mpr
  have pos := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hp,show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at pos

/-- Left polar factor for a rectangular matrix, including singular Gram matrices. -/
theorem left_factor (X : Matrix I J ℂ) :
    let R := CFC.sqrt (X*Xᴴ)
    ∃ W : Matrix I J ℂ, R*W=X ∧ X*Wᴴ=R ∧ W*Wᴴ≤1 ∧ Wᴴ*W≤1 := by
  intro R
  have rr : R*R=X*Xᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have H : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let d := H.eigenvalues
  let diag (f : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (f i:ℂ))
  let j i := (d i)⁻¹
  let p i : ℝ := if d i=0 then 0 else 1
  let L := T (diag j)
  let P := T (diag p)
  have spec : R=T (diag d) := H.spectral_theorem
  have mult (f g : I → ℝ) : T (diag f)*T (diag g)=T (diag (fun i => f i*g i)) := by
    rw [← map_mul]; simp [diag,diagonal_mul_diagonal]
  have herm (f : I → ℝ) : (T (diag f))ᴴ=T (diag f) := by
    change star (T (diag f))=_
    rw [← map_star]; simp [diag,Matrix.star_eq_conjTranspose]
  have rl : R*L=P := by
    rw [spec]; dsimp only [L,P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,j,h]
  have hl : Lᴴ=L := herm j
  have hp : Pᴴ=P := herm p
  have lr : L*R=P := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose rl
  have act (f : I → ℝ) (hf : ∀ i,d i=0 → f i=0) : P*T (diag f)=T (diag f) := by
    dsimp only [P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,h,hf]
  have pr : P*R=R := by rw [spec]; exact act d (fun _ h => h)
  have pl : P*L=L := act j (fun i hi => by simp [j,hi])
  have pp : P*P=P := act p (fun i hi => by simp [p,hi])
  let W := L*X
  have gram : W*Wᴴ=P := by
    dsimp [W]; rw [conjTranspose_mul,show Lᴴ=L from herm j]
    calc
      _ = L*(X*Xᴴ)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← rr,← Matrix.mul_assoc,lr,pr,rl]
  have px : P*X=X := by
    have h : (1-P)*(X*Xᴴ)=0 := by rw [← rr,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,pr,sub_self,Matrix.zero_mul]
    have h' := (mul_self_mul_conjTranspose_eq_zero X (1-P)).mp h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at h'
  have rwx : R*W=X := by change R*(L*X)=_; rw [← Matrix.mul_assoc,rl,px]
  have pw : P*W=W := by change P*(L*X)=_; rw [← Matrix.mul_assoc,pl]
  have rp : R*P=R := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose pr
  refine ⟨W,rwx,?_,by rw [gram]; exact proj_le hp pp,proj_le (by simp) ?_⟩
  · calc
      X*Wᴴ = R*(W*Wᴴ) := by rw [← Matrix.mul_assoc,rwx]
      _ = _ := by rw [gram,rp]
  · calc
      _ = Wᴴ*((W*Wᴴ)*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,pw]
end PartialTraceFidelity
end

noncomputable section
open QAlgorithms Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SymmetryResource
theorem partial_state {R S : Type*} [Fintype R] [Fintype S]
    {A : Matrix (R×S) (R×S) ℂ} (hA : IsDensityMatrix A) : IsDensityMatrix (traceLeft A) := by
  have eq : traceLeft A = ∑ i : R,A.submatrix (Prod.mk i) (Prod.mk i) := by
    ext k l; simp [traceLeft,Matrix.sum_apply]
  refine ⟨eq ▸ posSemidef_sum _ (fun i _ => hA.1.submatrix _),?_⟩
  change (∑ k, ∑ j, A (j,k) (j,k)) = 1
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : R × S => A z z)]
  exact hA.2

end SymmetryResource
end

namespace ReferenceRegister
open QAlgorithms
def firstChannel {P T S : Type*} (N : Superop P T) : Superop (P × S) (T × S) :=
  fun X => Matrix.of fun a b => N (Matrix.of fun p q => X (p,a.2) (q,b.2)) a.1 b.1
end ReferenceRegister
noncomputable section
open QAlgorithms Matrix ReferenceRegister
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace PurifierChannel
variable {P S T J K : Type*} [Fintype P] [Fintype S] [Fintype T] [Fintype J] [Fintype K]
  [DecidableEq P] [DecidableEq S] [DecidableEq T] [DecidableEq J] [DecidableEq K]
local notation:max "M" A:arg => Matrix A A ℂ
theorem align (X : Matrix S P ℂ) (Y : Matrix S J ℂ) (g : X*Xᴴ=Y*Yᴴ) :
    ∃ D : Matrix P J ℂ, ∃ H : M P, X*D=Y ∧ X*H=0 ∧ D*Dᴴ+H*Hᴴ=1 := by
  obtain ⟨U,_,xu,_,uu⟩ := PartialTraceFidelity.left_factor X
  obtain ⟨V,rv,_,vv,_⟩ := PartialTraceFidelity.left_factor Y
  let D := Uᴴ*V
  have xd : X*D=Y := by dsimp [D]; rw [← Matrix.mul_assoc,xu,g,rv]
  have le : D*Dᴴ≤1 := by
    apply le_trans _ uu; apply Matrix.le_iff.mpr
    have p := (Matrix.le_iff.mp vv).mul_mul_conjTranspose_same Uᴴ
    simpa only [D,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul] using p
  let H := CFC.sqrt (1-D*Dᴴ)
  have hh : Hᴴ=H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have hs : H*Hᴴ=1-D*Dᴴ := by rw [hh]; exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr le)
  refine ⟨D,H,xd,Matrix.self_mul_conjTranspose_eq_zero.mp ?_,by rw [hs]; abel⟩
  calc (X*H)*(X*H)ᴴ = X*(H*Hᴴ)*Xᴴ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
       _ = X*Xᴴ-(X*D)*(X*D)ᴴ := by rw [hs]; simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
       _ = 0 := by rw [xd,g,sub_self]

def amplitude (v : EuclideanSpace ℂ (P×S)) : Matrix S P ℂ := fun s p => v (p,s)
def flatten (C : Matrix (T×S) J ℂ) : Matrix S (T×J) ℂ := fun s u => C (u.1,s) u.2
theorem flatten_gram (C : Matrix (T×S) J ℂ) :
    flatten C*(flatten C)ᴴ=traceLeft (C*Cᴴ) := by
  ext; simp [flatten,traceLeft,mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
theorem input_gram (v : EuclideanSpace ℂ (P×S)) :
    amplitude v*(amplitude v)ᴴ=traceLeft (pureDensity v) := by
  ext; simp [amplitude,traceLeft,pureDensity,mul_apply,conjTranspose_apply,Complex.star_def]

theorem apply_pure (F : K → Matrix T P ℂ) (v : EuclideanSpace ℂ (P×S)) (a b : T×S) :
    firstChannel (krausApply F) (pureDensity v) a b =
      ∑ k,(amplitude v*(F k)ᵀ) a.2 a.1 * conj ((amplitude v*(F k)ᵀ) b.2 b.1) := by
  let u (s : S) : P → ℂ := fun p => v (p,s)
  change (∑ k, F k * Matrix.vecMulVec (u a.2) (star (u b.2)) * (F k)ᴴ) a.1 b.1=_
  rw [Matrix.sum_apply]; apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  simp [Matrix.vecMulVec,Matrix.vecMul,Matrix.mulVec,dotProduct,amplitude,u,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]

/-- A local channel on the purifying register realizes every positive extension
with the same retained marginal. No full-rank assumption is needed. -/
theorem realize [Nonempty T] (v : EuclideanSpace ℂ (P×S)) (W : M (T×S)) (hw : W.PosSemidef)
    (hm : traceLeft (pureDensity v)=traceLeft W) :
    ∃ N : Superop P T, IsChannel N ∧ firstChannel N (pureDensity v)=W := by
  classical
  let C := CFC.sqrt W
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=W := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hw.nonneg
  let X := amplitude v
  have g : X*Xᴴ=flatten C*(flatten C)ᴴ := by rw [flatten_gram,cc,← hm,input_gram]
  obtain ⟨D,H,xd,xh,complete⟩ := align X (flatten C) g
  let t0 : T := Classical.choice inferInstance
  let F : ((T×S) ⊕ P) → Matrix T P ℂ := Sum.elim
    (fun k t p => D p (t,k)) (fun k t p => if t=t0 then H p k else 0)
  have fl (k : T×S) (t : T) (p : P) : F (.inl k) t p=D p (t,k) := rfl
  have fr (k : P) (t : T) (p : P) : F (.inr k) t p=(if t=t0 then H p k else 0) := rfl
  have good (k : T×S) (s : S) (t : T) : (X*(F (.inl k))ᵀ) s t=C (t,s) k :=
    congrFun (congrFun xd s) (t,k)
  have bad (k : P) (s : S) (t : T) : (X*(F (.inr k))ᵀ) s t=0 := by
    by_cases h : t=t0
    · simpa [Matrix.mul_apply,fr,h] using congrFun (congrFun xh s) k
    · simp [Matrix.mul_apply,fr,h]
  have tp : IsKrausFamily F := by
    ext i j
    have e := congrFun (congrFun complete j) i
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at e
    change (∑ k,(F k)ᴴ*F k) i j=_
    rw [Matrix.sum_apply,Fintype.sum_sum_type]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,fl,fr]
    simp [apply_ite,ite_mul,mul_ite,Finset.sum_ite_irrel]
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type,mul_comm,Matrix.one_apply,eq_comm,Complex.star_def] using e
  let e := (Fintype.equivFin ((T×S) ⊕ P)).symm
  refine ⟨krausApply F,⟨_,fun i => F (e i),?_,?_⟩,?_⟩
  · unfold IsKrausFamily; rw [Equiv.sum_comp e (fun k => (F k)ᴴ*F k)]; exact tp
  · intro Z; unfold krausApply; exact (Equiv.sum_comp e (fun k => F k*Z*(F k)ᴴ)).symm
  · ext a b
    rw [apply_pure,Fintype.sum_sum_type]
    change (∑ k,(X*(F (.inl k))ᵀ) _ _ * conj ((X*(F (.inl k))ᵀ) _ _))+
      (∑ k,(X*(F (.inr k))ᵀ) _ _ * conj ((X*(F (.inr k))ᵀ) _ _))=_
    simp only [good,bad,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    exact congrFun (congrFun cc a) b
end PurifierChannel
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open ReferenceRegister (firstChannel)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace ReferenceCompression
variable {P T S B K : Type*} [Fintype P] [Fintype T] [Fintype S] [Fintype B] [Fintype K]
  [DecidableEq P] [DecidableEq T] [DecidableEq S] [DecidableEq B]

private theorem prepare [Nonempty T] (W : Mat (T × S)) (hw : IsDensityMatrix W) :
    ∃ V : Mat (S × S), IsDensityMatrix V ∧ ∃ C : Superop S T, IsChannel C ∧
    firstChannel C V=W := by
  let ρ := traceLeft W
  have hd : IsDensityMatrix ρ := SymmetryResource.partial_state hw
  let A := CFC.sqrt ρ
  let v : EuclideanSpace ℂ (S × S) := WithLp.toLp 2 (fun x => A x.2 x.1)
  have hA : Aᴴ=A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1.eq
  have marg : traceLeft (pureDensity v)=ρ := by
    rw [← PurifierChannel.input_gram]
    change A*Aᴴ=ρ
    rw [hA]; exact CFC.sqrt_mul_sqrt_self _ hd.1.nonneg
  have tr : (pureDensity v).trace=1 := by
    have h := congrArg Matrix.trace marg
    have trleft (X : Mat (S × S)) : (traceLeft X).trace=X.trace := by
      change (∑ i,∑ j,X (j,i) (j,i))=_
      rw [Finset.sum_comm,← Fintype.sum_prod_type (fun x : S × S => X x x)]; rfl
    rw [trleft] at h; exact h.trans hd.2
  exact ⟨pureDensity v,⟨Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp v),tr⟩,PurifierChannel.realize v W hw.1 marg⟩

private def lifted (A : Matrix T P ℂ) : Matrix (T × B) (P × B) ℂ := A ⊗ₖ (1:Mat B)
private theorem lifted_tp (A : K → Matrix T P ℂ) (ha : IsKrausFamily A) :
    IsKrausFamily (fun k => lifted (B:=B) (A k)) := by
  unfold IsKrausFamily lifted
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]
  let L := (kroneckerBilinear (R:=ℂ) (α:=ℂ) (l:=P) (m:=P) (n:=B) (p:=B)).flip (1:Mat B)
  change (∑ j,L ((A j)ᴴ*A j))=1
  rw [← map_sum,show ∑ j,(A j)ᴴ*A j=1 from ha]; exact one_kronecker_one

private theorem lifted_action (A : K → Matrix T P ℂ) (X : Mat (P × B)) :
    firstChannel (krausApply A) X=krausApply (fun k => lifted (B:=B) (A k)) X := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [firstChannel,krausApply,Matrix.of_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  simp [lifted,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    conjTranspose_apply,Matrix.of_apply,ite_mul,mul_ite,apply_ite,Finset.sum_ite_irrel]

private theorem pullback (C : Superop P T) (hc : IsChannel C) (Q : Mat (T × B)) (hq : IsEffect Q) :
    ∃ E : Mat (P × B), IsEffect E ∧ ∀ X, effectProb E X=effectProb Q (firstChannel C X) := by
  obtain ⟨k,A,hA,h⟩ := hc
  let D j := lifted (B:=B) (A j)
  let pull (M : Mat (T × B)) := ∑ j,(D j)ᴴ*M*D j
  have pos (M : Mat (T × B)) (hp : M.PosSemidef) : (pull M).PosSemidef :=
    posSemidef_sum _ (fun j _ => hp.conjTranspose_mul_mul_same _)
  have tp : ∑ j,(D j)ᴴ*D j=1 := lifted_tp A hA
  have sub : pull (1-Q) = 1-pull Q := by
    simp only [pull,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib,tp]
  refine ⟨pull Q,⟨pos Q hq.1,sub ▸ pos (1-Q) hq.2⟩,?_⟩
  intro X
  rw [show C=krausApply A from funext h,lifted_action]
  apply congrArg Complex.re
  change (pull Q * X).trace=(Q*(∑ j,D j * X * (D j)ᴴ)).trace
  simp only [pull,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (D j)ᴴ]
  simp only [Matrix.mul_assoc]

private theorem kraus_linear (C : Superop P T) (hc : IsChannel C) :
    ∃ L : Mat P →ₗ[ℂ] Mat T, ∀ Y,C Y=L Y := by
  obtain ⟨m,A,_,h⟩ := hc
  refine ⟨⟨⟨C,?_⟩,?_⟩,fun _ => rfl⟩
  · intro X Y; simp only [h,krausApply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  · intro t X; simp only [h,krausApply,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]; rfl

private theorem commute {a b k : ℕ} (C : Superop P T) (hc : IsChannel C) (F : Maps a b)
    (X : Mat (P × (Fin k → Fin a))) :
    idTensorSuperop (piSuperop (fun _ : Fin k => (F : Superop (Fin a) (Fin b)))) (firstChannel C X)=
    firstChannel C (idTensorSuperop (piSuperop (fun _ : Fin k => (F : Superop (Fin a) (Fin b)))) X) := by
  obtain ⟨L,hL⟩ := kraus_linear C hc
  ext ⟨p,y⟩ ⟨q,z⟩
  let c (x w : Fin k → Fin a) := ∏ i,F (Matrix.single (x i) (w i) 1) (y i) (z i)
  let block (x w : Fin k → Fin a) : Mat P := fun a b => X (a,x) (b,w)
  change (∑ x,∑ w,C (block x w) p q*c x w)=C _ p q
  have eq : (Matrix.of (fun a b : P => ∑ x,∑ w,X (a,x) (b,w)*c x w))=∑ x,∑ w,c x w • block x w := by
    ext i j
    simp only [Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => mul_comm _ _))
  change _=C (Matrix.of (fun a b : P => ∑ x,∑ w,X (a,x) (b,w)*c x w)) p q
  rw [eq]; simp only [hL,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [mul_comm]

/-- Compress any finite reference into a reference whose dimension equals the
input dimension. All channel acceptance probabilities are preserved simultaneously. -/
theorem compress {d b : ℕ} [Nonempty T] (W : Mat (T × (Fin 1 → Fin d))) (hw : IsDensityMatrix W)
    (Q : Mat (T × (Fin 1 → Fin b))) (hq : IsEffect Q) :
    ∃ z : ChannelOutputs.Tester d d b, ∀ F : Maps d b,
      effectProb z.2.val (output d 1 F z.1.val)=
        effectProb Q (idTensorSuperop (piSuperop (fun _ : Fin 1 => (F : Superop (Fin d) (Fin b)))) W) := by
  obtain ⟨V,hV,C,hC,eq⟩ := prepare W hw
  obtain ⟨E,hE,act⟩ := pullback C hC Q hq
  refine ⟨(⟨V,hV,trivial⟩,⟨E,hE⟩),?_⟩
  intro F; rw [act,← eq]; exact congrArg (effectProb Q) (commute C hC F V).symm
end ReferenceCompression
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ReferenceCompression
variable {J R S : Type*} [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq J] [DecidableEq R] [DecidableEq S]
private def perm : (J × R) × S ≃ (R × S) × J where
  toFun x := ((x.1.2,x.2),x.1.1)
  invFun x := ((x.2,x.1.1),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
private def flags (M : J → Mat (R × S)) : Mat ((J × R) × S) :=
  (blockDiagonal M).submatrix perm perm
private theorem flags_pos {M : J → Mat (R × S)} (h : ∀ j,(M j).PosSemidef) : (flags M).PosSemidef := by
  let C j := CFC.sqrt (M j)
  have gram j : M j = C j*(C j)ᴴ := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M j))).1.eq
    change M j = C j*(CFC.sqrt (M j))ᴴ; rw [hh]; exact (CFC.sqrt_mul_sqrt_self _ (h j).nonneg).symm
  apply Matrix.PosSemidef.submatrix
  rw [show M=(fun j => C j*(C j)ᴴ) from funext gram,blockDiagonal_mul,← blockDiagonal_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _
private theorem flags_trace (M : J → Mat (R × S)) : (flags M).trace=∑ j,(M j).trace := by
  exact (Equiv.sum_comp perm (fun x => blockDiagonal M x x)).trans (trace_blockDiagonal M)
private theorem flags_effect {M : J → Mat (R × S)} (h : ∀ j,IsEffect (M j)) : IsEffect (flags M) := by
  have eq : flags (1-M)=1-flags M := by
    unfold flags; rw [blockDiagonal_sub,blockDiagonal_one,submatrix_sub]; change (1:Mat ((R × S) × J)).submatrix perm perm - _ = _; rw [submatrix_one_equiv]
  exact ⟨flags_pos (fun j => (h j).1),eq ▸ flags_pos (fun j => (h j).2)⟩
private theorem flags_prob (A X : J → Mat (R × S)) : effectProb (flags A) (flags X)=∑ j,effectProb (A j) (X j) := by
  have eq : flags A*flags X=flags (fun j => A j*X j) := by unfold flags; rw [submatrix_mul_equiv,← blockDiagonal_mul]
  simp only [effectProb,eq,flags_trace,Complex.re_sum]

/-- A finite randomized test has a single physical implementation with reference
dimension equal to the input dimension, preserving acceptance on every map. -/
theorem realize_mixture {a b m : ℕ} (ha : 0<a) (w : stdSimplex ℝ (Fin m))
    (z : Fin m → ChannelOutputs.Tester a a b) :
    ∃ u : ChannelOutputs.Tester a a b, ∀ F : Maps a b,
    effectProb u.2.val (output a 1 F u.1.val)=
      ∑ j,w.val j*effectProb (z j).2.val (output a 1 F (z j).1.val) := by
  classical
  have hm : 0 < m := by
    by_contra! h; have e : m=0 := by omega
    subst m; have := w.property.2; simp at this
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let W j := w.val j • (z j).1.val
  let Q j := (z j).2.val
  have hW : IsDensityMatrix (flags W) := by
    refine ⟨flags_pos (fun j => Matrix.nonneg_iff_posSemidef.mp (smul_nonneg (w.property.1 j) (z j).1.property.1.1.nonneg)),?_⟩
    rw [flags_trace]; simp only [W,trace_smul,fun j => (z j).1.property.1.2,Complex.real_smul,smul_eq_mul,mul_one,← Complex.ofReal_sum,w.property.2,Complex.ofReal_one]
  obtain ⟨u,hu⟩ := compress (flags W) hW (flags Q) (flags_effect (fun j => (z j).2.property))
  refine ⟨u,fun F => (hu F).trans ?_⟩
  let Y j := output a 1 F (z j).1.val
  have eq : idTensorSuperop (piSuperop (fun _ : Fin 1 => (F : Superop (Fin a) (Fin b)))) (flags W)=
      flags (fun j => w.val j • Y j) := by
    ext ⟨⟨j,t⟩,y⟩ ⟨⟨l,v⟩,y'⟩
    by_cases h : j=l
    · subst l; simp [idTensorSuperop,piSuperop,flags,Matrix.submatrix_apply,blockDiagonal_apply,perm,W,Y,
        output,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,mul_assoc]
    · simp [idTensorSuperop,piSuperop,flags,Matrix.submatrix_apply,blockDiagonal_apply,perm,h]
  rw [eq,flags_prob]
  simp [effectProb,Matrix.mul_smul,trace_smul,Complex.real_smul,Q,Y]

theorem diamond_of_pairwise {d : ℕ} (hd : 0<d) (N : Maps d d) (hN : IsChannel N) (hn : N ∉ MU d)
    (pairwise : ∀ F ∈ MU d, ∃ z : ChannelOutputs.Tester d d d, diamondDistance d hd N/2 ≤ ChannelOutputs.gain F N z) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ F ∈ MU d, IntrinsicLearning.diamondNorm d hd (F.toLinearMap-N.toLinearMap)=diamondDistance d hd N := by
  apply ChannelOutputs.diamond_of_pairwise_and_realization hd N hN hn pairwise
  intro m w z
  obtain ⟨u,hu⟩ := realize_mixture hd w z
  exact ⟨u,fun F _ => by simp only [ChannelOutputs.gain,hu,mul_sub,Finset.sum_sub_distrib,le_refl]⟩
end ReferenceCompression
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace DiamondBlocks
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem right_polar (X : Mat I) :
    ∃ W : Mat I, W*X=CFC.abs X ∧ X=Wᴴ*CFC.abs X ∧ W*Wᴴ≤1 := by
  obtain ⟨W,hw,hx,hu,_⟩ := PartialTraceFidelity.left_factor Xᴴ
  simp only [conjTranspose_conjTranspose] at hw hx
  have h : (CFC.abs X)ᴴ=CFC.abs X := (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).1.eq
  change CFC.abs X*W=Xᴴ at hw
  change Xᴴ*Wᴴ=CFC.abs X at hx
  refine ⟨W,?_,?_,hu⟩
  · simpa only [conjTranspose_mul,conjTranspose_conjTranspose,h] using congrArg Matrix.conjTranspose hx
  · simpa only [conjTranspose_mul,conjTranspose_conjTranspose,h] using (congrArg Matrix.conjTranspose hw).symm

private theorem abs_trace (X : Mat I) : (CFC.abs X).trace=(traceNorm X:ℂ) := by
  have h : traceNorm X=(CFC.abs X).trace.re := by
    unfold traceNorm CFC.abs
    rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg _),cfcₙ_eq_cfc]; rfl
  rw [h]
  apply Eq.symm; apply Complex.conj_eq_iff_re.mp
  change star _=_
  rw [← trace_conjTranspose,(Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).1.eq]

theorem positive_dilation (X : Mat I) :
    ∃ A B : Mat I, (fromBlocks A X Xᴴ B).PosSemidef ∧
      A.trace=(traceNorm X:ℂ) ∧ B.trace=(traceNorm X:ℂ) := by
  obtain ⟨W,wx,xw,_⟩ := right_polar X
  let C := CFC.sqrt (CFC.abs X)
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=CFC.abs X := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _)
  let D := Wᴴ*C
  have off : D*Cᴴ=X := by dsimp [D]; rw [Matrix.mul_assoc,cc,← xw]
  have off' : C*Dᴴ=Xᴴ := by simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose off
  refine ⟨D*Dᴴ,C*Cᴴ,?_,?_,cc ▸ abs_trace X⟩
  · have h := posSemidef_self_mul_conjTranspose (Matrix.fromRows D C)
    rwa [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,off,off'] at h
  · calc (D*Dᴴ).trace = (X*W).trace := by
          change (D*(Wᴴ*C)ᴴ).trace=_; rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,off]
         _ = _ := by rw [trace_mul_comm,wx,abs_trace]

def blockEffect (W : Mat I) : Mat (I ⊕ I) := (2:ℝ)⁻¹ • fromBlocks 1 Wᴴ W 1
theorem dual_effect (Y : Mat I) :
    ∃ W : Mat I, IsEffect (blockEffect W) ∧ (W*Y).trace=(traceNorm Y:ℂ) := by
  obtain ⟨W,wy,_,hw⟩ := right_polar Y
  have pos (L : Mat I) (h : L*Lᴴ ≤ 1) : (blockEffect L).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply smul_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    apply Matrix.nonneg_iff_posSemidef.mpr
    letI : Invertible (1:Mat I) := invertibleOne
    have eq := (Matrix.PosDef.fromBlocks₁₁ Lᴴ (1:Mat I) (Matrix.PosDef.one : (1:Mat I).PosDef)).mpr
    simpa using eq (by simpa using Matrix.le_iff.mp h)
  have neg : (-W)*(-W)ᴴ≤1 := by simpa using hw
  have ce : 1-blockEffect W=blockEffect (-W) := by
    apply sub_eq_of_eq_add
    unfold blockEffect
    rw [← smul_add,fromBlocks_add]
    simp only [conjTranspose_neg,neg_add_cancel]
    have dbl : (fromBlocks (1+1:Mat I) 0 0 (1+1:Mat I)) =
        (1:Mat (I ⊕ I))+1 := by simpa only [fromBlocks_one,add_zero] using (fromBlocks_add (1:Mat I) (0:Mat I) 0 (1:Mat I) 1 0 0 1).symm
    rw [dbl,smul_add,← add_smul]; norm_num
  exact ⟨W,⟨pos W hw,ce ▸ pos _ neg⟩,wy ▸ abs_trace Y⟩

theorem tr_blocks (A B C D : Mat I) : (fromBlocks A B C D).trace=A.trace+D.trace := by
  change (∑ i : I ⊕ I,fromBlocks A B C D i i)=_
  rw [Fintype.sum_sum_type]; rfl

theorem block_prob (W A X B : Mat I) :
    effectProb (blockEffect W) (fromBlocks A X Xᴴ B)=
      (A.trace.re+B.trace.re)/2+(W*X).trace.re := by
  have cross : (Wᴴ*Xᴴ).trace.re=(W*X).trace.re := by
    rw [← conjTranspose_mul,trace_conjTranspose,Complex.star_def,Complex.conj_re,trace_mul_comm]
  simp only [effectProb,blockEffect,Matrix.smul_mul,fromBlocks_multiply,tr_blocks,one_mul,
    trace_smul,trace_add,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_ofNat,
    Complex.add_re,cross]
  norm_num [Complex.mul_re]; rw [cross]; ring
end DiamondBlocks
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace DiamondBridge
variable {R I : Type*} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]

private theorem prob_reindex {J : Type*} [Fintype J] (e : J ≃ I) (A B : Mat I) :
    effectProb (A.submatrix e e) (B.submatrix e e)=effectProb A B := by
  unfold effectProb; rw [submatrix_mul_equiv]
  exact congrArg Complex.re (Equiv.sum_comp e (fun i => (A*B) i i))

theorem state_reindex {J : Type*} [Fintype J] (e : J ≃ I) {A : Mat I} (h : IsDensityMatrix A) :
    IsDensityMatrix (A.submatrix e e) :=
  ⟨h.1.submatrix _,(Equiv.sum_comp e (fun i => A i i)).trans h.2⟩
theorem effect_reindex {J : Type*} [Fintype J] [DecidableEq J] (e : J ≃ I) {A : Mat I} (h : IsEffect A) :
    IsEffect (A.submatrix e e) := by
  refine ⟨h.1.submatrix _,?_⟩
  have h' := h.2.submatrix e
  change ((1-A).submatrix e e).PosSemidef at h'
  simpa only [submatrix_sub,Pi.sub_apply,submatrix_one_equiv] using h'

def amp {a b : ℕ} (F : Maps a b) : Superop (R × Fin a) (R × Fin b) := idTensorSuperop F
private theorem singleton_apply {a b} (F : Maps a b) (X : Mat (Fin a)) (y z : Fin 1 → Fin b) :
    piSuperop (fun _ : Fin 1 => (F : Superop (Fin a) (Fin b)))
      (X.submatrix (fun x : Fin 1 → Fin a => x 0) (fun x => x 0)) y z=F X (y 0) (z 0) := by
  let e := (Equiv.funUnique (Fin 1) (Fin a)).symm
  change (∑ x : Fin 1 → Fin a,∑ w : Fin 1 → Fin a,X (x 0) (w 0) * ∏ i,F (Matrix.single (x i) (w i) 1) (y i) (z i))=_
  simp only [Fin.prod_univ_one]
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e (fun w : Fin 1 → Fin a => _ * F (Matrix.single _ (w 0) 1) _ _)]
  have ex : X=∑ i,∑ j,X i j • Matrix.single i j (1:ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single X
  conv_rhs => rw [ex]
  simp only [map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul]; rfl

theorem realize_standard {d b : ℕ} [Nonempty R] (W : Mat (R × Fin d)) (hW : IsDensityMatrix W)
    (Q : Mat (R × Fin b)) (hQ : IsEffect Q) :
    ∃ z : ChannelOutputs.Tester d d b, ∀ F : Maps d b,
      effectProb z.2.val (output d 1 F z.1.val)=effectProb Q (amp F W) := by
  let ea := Equiv.prodCongr (Equiv.refl R) (Equiv.funUnique (Fin 1) (Fin d))
  let eb := Equiv.prodCongr (Equiv.refl R) (Equiv.funUnique (Fin 1) (Fin b))
  obtain ⟨z,hz⟩ := ReferenceCompression.compress _ (state_reindex ea hW) _ (effect_reindex eb hQ)
  refine ⟨z,fun F => (hz F).trans ?_⟩
  have eq : idTensorSuperop (piSuperop (fun _ : Fin 1 => (F : Superop (Fin d) (Fin b)))) (W.submatrix ea ea)=
      (amp F W).submatrix eb eb := by
    ext ⟨i,y⟩ ⟨j,v⟩; exact singleton_apply F (W.submatrix (Prod.mk i) (Prod.mk j)) y v
  rw [eq,prob_reindex]

theorem amp_trace {a b : ℕ} (F : Maps a b) (hF : IsChannel F) (X : Mat (R × Fin a)) :
    (amp F X).trace=X.trace := by
  obtain ⟨k,A,hA,h⟩ := hF
  have tp (Z : Mat (Fin a)) : (F Z).trace=Z.trace := by
    rw [h]; simp only [krausApply,trace_sum,fun j => trace_mul_cycle (A j) Z (A j)ᴴ]; rw [
      ← trace_sum,← Matrix.sum_mul,show ∑ j,(A j)ᴴ*A j=1 from hA,one_mul]
  change (∑ p : R × Fin b,F (X.submatrix (Prod.mk p.1) (Prod.mk p.1)) p.2 p.2)=_
  rw [Fintype.sum_prod_type]
  change (∑ i : R,(F (X.submatrix (Prod.mk i) (Prod.mk i))).trace)=_
  simp only [tp]; exact (Fintype.sum_prod_type (fun p : R × Fin a => X p p)).symm

theorem amp_star {a b : ℕ} (F : Maps a b) (hF : IsChannel F) (X : Mat (R × Fin a)) :
    amp F Xᴴ=(amp F X)ᴴ := by
  obtain ⟨k,A,hA,h⟩ := hF
  have herm (Z : Mat (Fin a)) : F Zᴴ=(F Z)ᴴ := by
    simp only [h,krausApply,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  ext ⟨i,y⟩ ⟨j,z⟩
  exact congrArg (fun M : Mat (Fin b) => M y z) (herm (X.submatrix (Prod.mk j) (Prod.mk i)))

theorem amp_scale {a b : ℕ} (F : Maps a b) (t : ℝ) (X : Mat (R × Fin a)) :
    amp F (t • X)=t • amp F X := by
  ext p q
  let Z := X.submatrix (Prod.mk p.1) (Prod.mk q.1)
  have eq : (t • X).submatrix (Prod.mk p.1) (Prod.mk q.1)=(t:ℂ) • Z := by
    ext i j; simp [Matrix.smul_apply,Matrix.submatrix_apply,Z,Complex.real_smul]
  change F ((t • X).submatrix (Prod.mk p.1) (Prod.mk q.1)) p.2 q.2=_
  rw [eq,map_smul]
  simp [amp,idTensorSuperop,Z,Matrix.smul_apply,Complex.real_smul,Matrix.submatrix]
end DiamondBridge
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open DiamondBridge DiamondBlocks
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace DiamondPair
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
private def splitRef : (R ⊕ R) × S ≃ (R × S) ⊕ (R × S) := Equiv.sumProdDistrib _ _ _
private def pack (M : Mat ((R × S) ⊕ (R × S))) := M.submatrix splitRef splitRef
private theorem pack_prob (E X : Mat ((R × S) ⊕ (R × S))) :
    effectProb (pack E) (pack X)=effectProb E X := by
  unfold effectProb pack; rw [submatrix_mul_equiv]
  exact congrArg Complex.re (Equiv.sum_comp splitRef (fun p => (E*X) p p))
private theorem action {a b : ℕ} (F : Maps a b) (A B C D : Mat (R × Fin a)) :
    amp F (pack (fromBlocks A B C D))=pack (fromBlocks (amp F A) (amp F B) (amp F C) (amp F D)) := by
  ext ⟨i,u⟩ ⟨j,v⟩; cases i <;> cases j <;> rfl

private theorem max_input {d : ℕ} (hd : 0<d) (F : Maps d d) :
    ∃ X : Mat (Fin d × Fin d), traceNorm X ≤ 1 ∧ traceNorm (amp F X)=IntrinsicLearning.diamondNorm d hd F.toLinearMap := by
  let f (X : Mat (Fin d × Fin d)) := traceNorm (amp F X)
  have cf : Continuous f := by
    apply DiamondGeometry.continuous_trace_norm.comp
    apply continuous_matrix; intro i j
    have cb : Continuous (fun X : Mat (Fin d × Fin d) => X.submatrix (Prod.mk i.1) (Prod.mk j.1)) := by
      apply continuous_matrix; intro u v; exact continuous_apply_apply _ _
    exact (continuous_apply_apply i.2 j.2).comp (F.continuous.comp cb)
  let K := {X : Mat (Fin d × Fin d) | traceNorm X≤1}
  have ne : K.Nonempty := ⟨0,by simp [K,traceNorm]⟩
  obtain ⟨X,hX,h⟩ := DiamondGeometry.compact_ball.exists_sSup_image_eq ne cf.continuousOn
  refine ⟨X,hX,h.symm.trans ?_⟩
  unfold IntrinsicLearning.diamondNorm
  apply congrArg sSup; ext v; constructor <;> rintro ⟨Y,hY,rfl⟩ <;> exact ⟨Y,hY,rfl⟩

private theorem distance_le {d : ℕ} (hd : 0<d) (N F : Maps d d) (hF : F ∈ MU d) :
    diamondDistance d hd N ≤ IntrinsicLearning.diamondNorm d hd (F-N).toLinearMap := by
  let f (G : Maps d d) := IntrinsicLearning.diamondNorm d hd (G-N).toLinearMap
  have cf : Continuous f := (DiamondGeometry.diamond_continuous hd).comp (continuous_id.sub continuous_const)
  have eq : diamondDistance d hd N = sInf (f '' MU d) := by
    unfold diamondDistance; apply congrArg sInf; ext v
    constructor <;> rintro ⟨G,hG,rfl⟩ <;> exact ⟨G,hG,rfl⟩
  rw [eq]; exact csInf_le ((DiamondGeometry.compact_MU d hd).image cf).bddBelow ⟨F,hF,rfl⟩

theorem physical_pair {d : ℕ} (hd : 0<d) (N : Maps d d) (hN : IsChannel N) (hn : N ∉ MU d)
    (F : Maps d d) (hF : F ∈ MU d) : ∃ z : ChannelOutputs.Tester d d d,
    diamondDistance d hd N/2 ≤ ChannelOutputs.gain F N z := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨X,hball,hmax⟩ := max_input hd (F-N)
  let Y := amp F X-amp N X
  have yn : traceNorm Y=IntrinsicLearning.diamondNorm d hd (F-N).toLinearMap := by
    have e : Y=amp (F-N) X := by ext; rfl
    exact e ▸ hmax
  have sep : diamondDistance d hd N ≤ traceNorm Y := yn ▸ distance_le hd N F hF
  have nx : X≠0 := by
    intro hx
    have hy : Y=0 := by
      subst X; ext i j
      change F (0:Mat (Fin d)) i.2 j.2-N 0 i.2 j.2=0
      simp
    have := DiamondGeometry.distance_positive hd N hn
    simp [hy,traceNorm] at sep; linarith
  have hpos := DiamondGeometry.trace_norm_pos nx
  obtain ⟨A,B,hM,trA,trB⟩ := positive_dilation X
  obtain ⟨W,hE,tw⟩ := dual_effect Y
  let M := fromBlocks A X Xᴴ B
  let t := (2 * traceNorm X)⁻¹
  have ht : 0<t := inv_pos.mpr (by positivity)
  have hs : IsDensityMatrix (t • M) := by
    refine ⟨Matrix.nonneg_iff_posSemidef.mp (smul_nonneg ht.le hM.nonneg),?_⟩
    simp only [M,trace_smul,tr_blocks,trA,trB,Complex.real_smul,smul_eq_mul,← Complex.ofReal_add,← Complex.ofReal_mul]
    rw [show t*(traceNorm X+traceNorm X)=1 from by dsimp [t]; field_simp; ring]; rfl
  obtain ⟨z,hz⟩ := realize_standard (R:=Fin d ⊕ Fin d) (pack (t • M)) (state_reindex splitRef hs)
    (pack (blockEffect W)) (effect_reindex splitRef hE)
  have val (G : Maps d d) (hG : IsChannel G) : effectProb z.2.val (output d 1 G z.1.val)=
      t*((A.trace.re+B.trace.re)/2+(W*amp G X).trace.re) := by
    rw [hz]
    have linear : pack (t • M)=t • pack M := by ext; rfl
    rw [linear,amp_scale]
    change (pack (blockEffect W)*(t • amp G (pack M))).trace.re=_
    rw [Matrix.mul_smul,trace_smul]
    change ((t:ℂ) * _).re = _
    rw [Complex.re_ofReal_mul]
    congr 1
    change effectProb (pack (blockEffect W)) (amp G (pack (fromBlocks A X Xᴴ B)))=_
    rw [action,amp_star G hG,pack_prob,block_prob,amp_trace G hG,amp_trace G hG]
  have cross : (W*amp F X).trace.re-(W*amp N X).trace.re=traceNorm Y := by
    simpa only [Y,Matrix.mul_sub,trace_sub,Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re tw
  have half : (1:ℝ)/2≤t := by
    rw [show t=1/(2*traceNorm X) from (one_div _).symm]
    apply (le_div_iff₀ (by positivity : 0<2*traceNorm X)).mpr
    linarith
  have ny := (DiamondGeometry.distance_positive hd N hn).le.trans sep
  refine ⟨z,?_⟩
  calc
    diamondDistance d hd N / 2 ≤ traceNorm Y / 2 := by linarith
    _ ≤ t * traceNorm Y := by nlinarith [mul_nonneg (sub_nonneg.mpr half) ny]
    _ = ChannelOutputs.gain F N z := by unfold ChannelOutputs.gain; rw [val F hF.1,val N hN,← cross]; ring
end DiamondPair
end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF p.31, Theorem 7, Eq.(126); square outside the minimum. -/
theorem _root_.solution (d : ℕ) (hd : 0 < d) (N : Maps d d)
    (hN : IsChannel N) (hn : N ∉ MU d) :
    let bound := (diamondDistance d hd N)^2 / (2 * Real.log 2)
    0 < bound ∧ ENNReal.ofReal bound ≤ blockExponent d (MU d) N 1 .unrestricted ∧
    ∃ Phi ∈ MU d, IntrinsicLearning.diamondNorm d hd (Phi.toLinearMap - N.toLinearMap) = diamondDistance d hd N := ReferenceCompression.diamond_of_pairwise hd N hN hn (DiamondPair.physical_pair hd N hN hn)

end QAlgorithms.Papers.Independent.Information100.P60

end
