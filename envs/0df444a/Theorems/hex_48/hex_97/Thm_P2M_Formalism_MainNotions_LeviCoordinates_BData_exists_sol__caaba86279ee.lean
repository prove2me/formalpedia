-- Prove2me | Theorems.hex_48.hex_97.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_exists_sol__caaba86279ee
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_BData_exists_sol__caaba86279ee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:04:09.617838+00:00
-- url     : https://prove2.me/theorems/4897b122-a5ef-5ecd-a8cf-b03d31270d71
-- title:
--   P2 M Formalism Main Notions Levi Coordinates BData exists sol  caaba86279ee: P2 M Formalism Main Notions Levi Coordinates BData exists sol  caaba86279ee
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates BData exists sol  caaba86279ee construction uses the P2 M Formalism Main Notions Levi Coordinates BData exists sol  caaba86279ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L235-L239

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem P2M_Formalism_MainNotions_LeviCoordinates_BData_exists_sol__caaba86279ee (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (s1 : X.OrbitSmooth) (s2 : X.OrbitNZ B)
    (s3 : X.CutStep B) (s4 : X.ConvolutionKernelIntegrable) (s5 : X.IdemStep B) (s6 : X.ProjectionSquareIntegrable B) (s7 : X.Pairing B) : ∃ W, X.IsSol W := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«BData».«exists_sol'» := P2M_Formalism_MainNotions_LeviCoordinates_BData_exists_sol__caaba86279ee
