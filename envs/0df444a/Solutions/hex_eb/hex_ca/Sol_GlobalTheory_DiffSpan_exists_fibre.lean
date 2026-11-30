-- Prove2me | solution 1 for GlobalTheory.DiffSpan.exists_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:08.254683+00:00
-- url     : https://prove2.me/submissions/8078fc77-e913-4eca-8e96-cade83b74a59

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ac.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOnto
import Theorems.hex_87.hex_80.Thm_GlobalTheory_DiffSpan_surjective_of_isLieBasis
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.DiffSpan
namespace GlobalTheory.DiffSpan
theorem _root_.solution (hU : ThetaUnifAV) (hB : Out.PolBaseChangeSt) {K : Type} [Field K] (σ : K →+* ℂ)
    (P : Out.PolAV (Sp K)) {v : Fin P.g → (epsR K ⟶ P.A)} (hv : IsLieBasis v) :
    ∃ (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ P.A.left) (v' : Fin P.g → (epsR ℂ ⟶ Q.A)) (u : HolUnif Q.A Q.L Q.g)
      (W : Fin P.g → Fin Q.g → ℂ), IsPolFibre σ P Q ψ ∧ (∀ i, IsTangent (v' i)) ∧ (∀ i, IsVecOver σ ψ (v i) (v' i)) ∧
      (∀ x, IsTangent x → ∃! w, u.IsDiff w x) ∧ (∀ w, ∃! x, IsTangent x ∧ u.IsDiff w x) ∧
      (∀ i, u.IsDiff (W i) (v' i)) ∧ Function.Bijective (Fintype.linearCombination ℂ W) := by
  obtain ⟨Q, ψ, hQ⟩ := exists_isPolFibre hB σ P
  have := P.isAb.comm
  have := Q.isAb.comm
  have := P.smoothDim
  obtain ⟨v', hv', ho⟩ := exists_isLieBasis_baseChange K ℂ σ P.A Q.A ψ hQ.2.1
    (SmoothOfRelativeDimension.smooth P.g _) _ v hv
  obtain ⟨rig, hrig⟩ := Q.rigid
  obtain ⟨u, -, -, -, -, -, hd, he, -⟩ := hU Q rig hrig
  choose W hW using fun i => (hd _ (hv'.1 i)).exists
  have hs := surjective_of_isLieBasis u hd he hv' hW
  exact ⟨Q, ψ, v', u, W, hQ, hv'.1, ho, hd, he, hW,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hQ.1])).2 hs, hs⟩
end GlobalTheory.DiffSpan
