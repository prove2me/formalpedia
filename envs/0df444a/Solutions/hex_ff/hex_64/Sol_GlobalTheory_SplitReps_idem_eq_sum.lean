-- Prove2me | solution 1 for GlobalTheory.SplitReps.idem_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:55:42.321493+00:00
-- url     : https://prove2.me/submissions/4396ed81-353c-4cf7-9110-5f93e637f2d0

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7}
namespace GlobalTheory.SplitReps
theorem _root_.solution (e : Af D.host.F) (he : e * e = e) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS : ∀ v, v ∈ S ↔ evalV D.host.F v e ≠ 0) : e = ∑ v ∈ S, singleV D.host.F v 1 := by
  refine af_ext _ fun w => ?_
  rw [map_sum]
  by_cases hw : w ∈ S
  · rw [Finset.sum_eq_single w (fun v _ hv => evalV_singleV_ne _ v _ hv.symm) (fun h => absurd hw h),
      evalV_singleV_same]
    have h1 := congrArg (evalV D.host.F w) he
    rw [map_mul] at h1
    exact mul_left_cancel₀ ((hS w).1 hw) (h1.trans (mul_one _).symm)
  · rw [Finset.sum_eq_zero fun v hv => evalV_singleV_ne _ v _ (fun h : w = v => hw (h ▸ hv))]
    by_contra h
    exact hw ((hS w).2 h)
end GlobalTheory.SplitReps
