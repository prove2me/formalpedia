-- Prove2me | Theorems.hex_00.hex_f1.Thm_GlobalTheory_HeatUniqGlob_sep
-- name    : GlobalTheory.HeatUniqGlob.sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:27:38.219481+00:00
-- url     : https://prove2.me/theorems/00f1bab2-3e61-5f7b-8f96-854120a11929
-- title:
--   Heat Uniq Glob: sep
-- statement:
--   The Heat Uniq Glob construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusInvariantHeatOperatorsDifferenceGlobal.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusInvariantHeatOperatorsDifferenceGlobal.lean#L28-L34

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_76.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftsSubEqSumInvariantFieldsStatement
import Definitions.hex_dc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudExtensionInvariantFieldCoeffsUniqueStatement
import Definitions.hex_55.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudWeightZeroCompatibleFunctionsEqBaseConstaStatement
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFieldCombKillsWeightZeroOfCoboundaryStatement
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorsDifferenceGlobal
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_67.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatUniqGlob
open GlobalTheory.HeatGlue GlobalTheory.KS

theorem GlobalTheory.HeatUniqGlob.sep {Γ : Type} [CommRing Γ] {c x y : Γ} (hc : 2 * c = 1) (h : ∀ k : ℕ, (k : Γ) * x + (k : Γ) ^ 2 * y = 0) :
    x = 0 ∧ y = 0 := by sorry
