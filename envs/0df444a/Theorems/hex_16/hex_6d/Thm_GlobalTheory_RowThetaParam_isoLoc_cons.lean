-- Prove2me | Theorems.hex_16.hex_6d.Thm_GlobalTheory_RowThetaParam_isoLoc_cons
-- name    : GlobalTheory.RowThetaParam.isoLoc_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:08:45.409488+00:00
-- url     : https://prove2.me/theorems/166de34f-9ecc-4adb-9982-a539b4b2ca01
-- title:
--   Row Theta Param: iso Loc cons
-- statement:
--   The Row Theta Param construction uses the iso Loc cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowParamOfThetaLiftBaseChange.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowParamOfThetaLiftBaseChange.lean#L18-L19

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.RowThetaParam
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.RowThetaParam.isoLoc_cons (p : Part A.CG) (L : List (Part A.CG)) (w : PlE H) :
    isoLoc N A (p :: L) w = A.lpSum (spehLoc N A p w) (isoLoc N A L w) := by sorry
