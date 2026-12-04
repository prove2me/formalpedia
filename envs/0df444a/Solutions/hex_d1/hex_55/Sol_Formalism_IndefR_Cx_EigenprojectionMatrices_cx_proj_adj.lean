-- Prove2me | solution 1 for Formalism.IndefR.Cx.EigenprojectionMatrices.cx_proj_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:25:10.007846+00:00
-- url     : https://prove2.me/submissions/b6d043c9-fcf4-423f-aa01-4476dabee10e

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_dd.hex_d2.Thm_Formalism_DivisionValues_stepA
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9c.hex_56.Thm_Formalism_L2_Col_eigProj_apply_mem
import Theorems.hex_53.hex_93.Thm_Formalism_L2_Col_sub_eigProj_mem
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
namespace EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ}
end EigenprojectionMatrices
namespace EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ}
section Proj
variable (hc : Col.PairComm B.op) (hs : Col.SplitOver B.op) (C : (B.Pl × ℕ → K) → Prop)
private theorem hform_eq_lemma {L : Type} [Field L] [StarRing L] {n : ℕ} (H : Matrix (Fin n) (Fin n) L)
    (x y : Fin n → L) : hform H x y = star x ⬝ᵥ H *ᵥ y := by
  simp only [hform, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, Matrix.mulVec, Pi.star_apply, starRingEnd_apply,
    RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end Proj
end EigenprojectionMatrices
namespace EigenprojectionMatrices
section Cx
variable {n d : ℕ} {I : Type}
variable (N : I → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
private theorem dotProduct_mulVec_eigAt_eq_zero_of_ne (hA : A.PosDef) (adj : ∀ i, ∃ i', A * N i = (N i')ᴴ * A)
    (hc : Col.PairComm (linF N)) {a b : I → ℂ} (hab : a ≠ b) {x y : Fin n → ℂ}
    (hx : x ∈ Col.eigAt (linF N) a) (hy : y ∈ Col.eigAt (linF N) b) : star x ⬝ᵥ A *ᵥ y = 0 := by
  obtain ⟨i, hne⟩ := Function.ne_iff.mp hab
  obtain ⟨i', hi⟩ := adj i
  have hAh : Aᴴ = A := hA.1
  have hi2 : A * N i' = (N i)ᴴ * A := by
    have e := congrArg Matrix.conjTranspose hi
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAh] at e
    exact e.symm
  have hpos : ∀ z : Fin n → ℂ, star z ⬝ᵥ A *ᵥ z = 0 → z = 0 := by
    intro z h0
    by_contra hz
    have h1 := hA.dotProduct_mulVec_pos hz
    rw [h0] at h1
    exact lt_irrefl _ h1
  have hF : ∀ u v : Fin n → ℂ, star u ⬝ᵥ A *ᵥ (N i *ᵥ v) = star (N i' *ᵥ u) ⬝ᵥ A *ᵥ v := by
    intro u v
    conv_lhs => rw [Matrix.mulVec_mulVec, hi, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [Matrix.star_mulVec]
  have hF2 : ∀ u v : Fin n → ℂ, star u ⬝ᵥ A *ᵥ (N i' *ᵥ v) = star (N i *ᵥ u) ⬝ᵥ A *ᵥ v := by
    intro u v
    conv_lhs => rw [Matrix.mulVec_mulVec, hi2, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [Matrix.star_mulVec]
  have ipR : ∀ (l : ℂ) (u v : Fin n → ℂ), star u ⬝ᵥ A *ᵥ ((Matrix.toLin' (N i) - l • 1) v) =
      star ((Matrix.toLin' (N i') - star l • 1) u) ⬝ᵥ A *ᵥ v := by
    intro l u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Matrix.toLin'_apply,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, star_sub, star_smul, star_star,
      sub_dotProduct, smul_dotProduct, hF]
  have ipR2 : ∀ (l : ℂ) (u v : Fin n → ℂ), star u ⬝ᵥ A *ᵥ ((Matrix.toLin' (N i') - l • 1) v) =
      star ((Matrix.toLin' (N i) - star l • 1) u) ⬝ᵥ A *ᵥ v := by
    intro l u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Matrix.toLin'_apply,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, star_sub, star_smul, star_star,
      sub_dotProduct, smul_dotProduct, hF2]
  have hTS : ∀ (c d : ℂ), Commute (Matrix.toLin' (N i) - c • 1) (Matrix.toLin' (N i') - d • 1) := by
    intro c d
    have hc' := hc i i'
    simp only [linF] at hc'
    exact (hc'.sub_right ((Commute.one_right _).smul_right d)).sub_left ((Commute.one_left _).smul_left c)
  have K1 : ∀ (l : ℂ) (z : Fin n → ℂ), (Matrix.toLin' (N i) - l • 1) z = 0 →
      (Matrix.toLin' (N i') - star l • 1) z = 0 := by
    intro l z hz
    apply hpos
    have hcm : (Matrix.toLin' (N i) - l • 1) ((Matrix.toLin' (N i') - star l • 1) z) =
        (Matrix.toLin' (N i') - star l • 1) ((Matrix.toLin' (N i) - l • 1) z) := by
      rw [← Module.End.mul_apply, (hTS l (star l)).eq, Module.End.mul_apply]
    rw [ipR2 (star l), star_star, hcm, hz, map_zero, star_zero, zero_dotProduct]
  have K2 : ∀ (l : ℂ) (z : Fin n → ℂ), (Matrix.toLin' (N i) - l • 1) ((Matrix.toLin' (N i) - l • 1) z) = 0 →
      (Matrix.toLin' (N i) - l • 1) z = 0 := by
    intro l z hz
    apply hpos
    rw [ipR l, K1 l _ hz, star_zero, zero_dotProduct]
  have K3 : ∀ (l : ℂ) (k : ℕ) (z : Fin n → ℂ), ((Matrix.toLin' (N i) - l • 1) ^ k) z = 0 →
      (Matrix.toLin' (N i) - l • 1) z = 0 := by
    intro l k
    induction k with
    | zero => intro z hz; rw [pow_zero, Module.End.one_apply] at hz; rw [hz, map_zero]
    | succ k ih => intro z hz; rw [pow_succ, Module.End.mul_apply] at hz; exact K2 l z (ih _ hz)
  simp only [Col.eigAt, Submodule.mem_iInf, linF] at hx hy
  obtain ⟨kx, hkx⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hx i)
  obtain ⟨ky, hky⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hy i)
  have hRa := K3 (a i) kx x hkx
  have hRb := K3 (b i) ky y hky
  have hRa' := K1 (a i) x hRa
  have e1 : star ((Matrix.toLin' (N i') - star (b i) • 1) x) ⬝ᵥ A *ᵥ y = 0 := by
    rw [← ipR (b i) x y, hRb, Matrix.mulVec_zero, dotProduct_zero]
  have e2 : (Matrix.toLin' (N i') - star (b i) • 1) x = (star (a i) - star (b i)) • x := by
    have e3 : (Matrix.toLin' (N i') - star (b i) • 1) x =
        (Matrix.toLin' (N i') - star (a i) • 1) x + (star (a i) - star (b i)) • x := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_smul]
      abel
    rw [e3, hRa', zero_add]
  rw [e2, star_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero] at e1
  rcases e1 with h | h
  · exfalso
    apply hne
    simpa only [star_sub, star_star, sub_eq_zero] using h
  · exact h
private theorem dotProduct_mulVec_eigSum_eq_zero_of_disjoint (hA : A.PosDef) (adj : ∀ i, ∃ i', A * N i = (N i')ᴴ * A)
    (hc : Col.PairComm (linF N)) {C1 C2 : (I → ℂ) → Prop} (h12 : ∀ y, C2 y → ¬ C1 y) {x y : Fin n → ℂ}
    (hx : x ∈ Col.eigSum (linF N) C1) (hy : y ∈ Col.eigSum (linF N) C2) : star x ⬝ᵥ A *ᵥ y = 0 := by
  have stepA : ∀ a, C1 a → ∀ x' ∈ Col.eigAt (linF N) a, hform A x' y = 0 := by
    intro a ha x' hx'
    have hle : Col.eigSum (linF N) C2 ≤ LinearMap.ker (hform A x') := by
      unfold Col.eigSum
      refine iSup₂_le fun b hb => ?_
      intro y' hy'
      rw [LinearMap.mem_ker, hform_eq_lemma]
      exact dotProduct_mulVec_eigAt_eq_zero_of_ne N A hA adj hc (a := a) (b := b) (fun hab => h12 b hb (hab ▸ ha)) hx' hy'
    have h := hle hy
    rwa [LinearMap.mem_ker] at h
  have hle : Col.eigSum (linF N) C1 ≤ LinearMap.ker ((hform A).flip y) := by
    unfold Col.eigSum
    refine iSup₂_le fun a ha => ?_
    intro x' hx'
    rw [LinearMap.mem_ker, LinearMap.flip_apply]
    exact stepA a ha x' hx'
  have h := hle hx
  rw [LinearMap.mem_ker, LinearMap.flip_apply, hform_eq_lemma] at h
  exact h
end Cx
end EigenprojectionMatrices
namespace EigenprojectionMatrices
section CxQ
variable {n d : ℕ} {I : Type} (N : I → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
end CxQ
end EigenprojectionMatrices
namespace EigenprojectionMatrices
section Transfer
variable {K : Type} [Field K] {I : Type} {N' : ℕ}
end Transfer
end EigenprojectionMatrices
namespace EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}
end EigenprojectionMatrices
namespace EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}
end EigenprojectionMatrices
section Main
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
end Main
end Formalism.IndefR.Cx
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {n d : ℕ} {I : Type}
variable (N : I → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution (hA : A.PosDef) (adj : ∀ i, ∃ i', A * N i = (N i')ᴴ * A)
    (hc : Col.PairComm (linF N)) (hs : Col.SplitOver (linF N)) (C : (I → ℂ) → Prop) :
    (LinearMap.toMatrix' (Col.eigProj hc hs C))ᴴ * A = A * LinearMap.toMatrix' (Col.eigProj hc hs C) := by
  have hsym : ∀ u v : Fin n → ℂ, star (LinearMap.toMatrix' (Col.eigProj hc hs C) *ᵥ u) ⬝ᵥ A *ᵥ v =
      star u ⬝ᵥ A *ᵥ (LinearMap.toMatrix' (Col.eigProj hc hs C) *ᵥ v) := by
    intro u v
    simp only [LinearMap.toMatrix'_mulVec]
    have o1 : star (Col.eigProj hc hs C u) ⬝ᵥ A *ᵥ (v - Col.eigProj hc hs C v) = 0 :=
      dotProduct_mulVec_eigSum_eq_zero_of_disjoint N A hA adj hc (C1 := C) (C2 := fun x => ¬ C x) (fun y hy => hy)
        (Col.eigProj_apply_mem hc hs C u) (Col.sub_eigProj_mem hc hs C v)
    have o2 : star (u - Col.eigProj hc hs C u) ⬝ᵥ A *ᵥ (Col.eigProj hc hs C v) = 0 :=
      dotProduct_mulVec_eigSum_eq_zero_of_disjoint N A hA adj hc (C1 := fun x => ¬ C x) (C2 := C) (fun y hy hn => hn hy)
        (Col.sub_eigProj_mem hc hs C u) (Col.eigProj_apply_mem hc hs C v)
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_eq_zero] at o1
    rw [star_sub, sub_dotProduct, sub_eq_zero] at o2
    exact o1.trans o2.symm
  have key : ∀ u v : Fin n → ℂ, star u ⬝ᵥ ((LinearMap.toMatrix' (Col.eigProj hc hs C))ᴴ * A) *ᵥ v =
      star u ⬝ᵥ (A * LinearMap.toMatrix' (Col.eigProj hc hs C)) *ᵥ v := by
    intro u v
    conv_lhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [← Matrix.mulVec_mulVec]
    exact hsym u v
  have hz : ∀ v : Fin n → ℂ, ((LinearMap.toMatrix' (Col.eigProj hc hs C))ᴴ * A) *ᵥ v =
      (A * LinearMap.toMatrix' (Col.eigProj hc hs C)) *ᵥ v := by
    intro v
    have h0 := key (((LinearMap.toMatrix' (Col.eigProj hc hs C))ᴴ * A) *ᵥ v -
      (A * LinearMap.toMatrix' (Col.eigProj hc hs C)) *ᵥ v) v
    rw [← sub_eq_zero, ← dotProduct_sub] at h0
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact hz v)
end Formalism.IndefR.Cx.EigenprojectionMatrices
