-- Prove2me | Theorems.hex_09.hex_d5.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData___equiv_3b2daae3637c
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_BData___equiv_3b2daae3637c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:04:10.190465+00:00
-- url     : https://prove2.me/theorems/09d5151f-bb34-5cb7-a1f3-44687d9da90f
-- title:
--   P2 M Formalism Main Notions Levi Coordinates BData   equiv 3b2daae3637c: P2 M Formalism Main Notions Levi Coordinates BData   equiv 3b2daae3637c
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates BData   equiv 3b2daae3637c construction uses the P2 M Formalism Main Notions Levi Coordinates BData   equiv 3b2daae3637c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L182-L186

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

theorem P2M_Formalism_MainNotions_LeviCoordinates_BData___equiv_3b2daae3637c (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hs : X.OrbitSmooth) {χ : Mat X.k X.r → ℝ}
    (hχ : X.IsCut B χ) : IsSPsiEquiv X.z X.ψ X.π (X.Φ B χ) := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«BData».«Φ_equiv» := P2M_Formalism_MainNotions_LeviCoordinates_BData___equiv_3b2daae3637c
