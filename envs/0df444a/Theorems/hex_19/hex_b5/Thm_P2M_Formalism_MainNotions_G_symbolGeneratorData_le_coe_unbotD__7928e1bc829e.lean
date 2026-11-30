-- Prove2me | Theorems.hex_19.hex_b5.Thm_P2M_Formalism_MainNotions_G_symbolGeneratorData_le_coe_unbotD__7928e1bc829e
-- name    : P2M_Formalism_MainNotions_G_symbolGeneratorData_le_coe_unbotD__7928e1bc829e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:07:39.509884+00:00
-- url     : https://prove2.me/theorems/19b5b036-781b-486a-8e8d-856305fed230
-- title:
--   P2 M Formalism Main Notions G symbol Generator Data le coe unbot D  7928e1bc829e: P2 M Formalism Main Notions G symbol Generator Data le coe unbot D  7928e1bc829e
-- statement:
--   The P2 M Formalism Main Notions G symbol Generator Data le coe unbot D  7928e1bc829e construction uses the P2 M Formalism Main Notions G symbol Generator Data le coe unbot D  7928e1bc829e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L21-L24

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees

theorem P2M_Formalism_MainNotions_G_symbolGeneratorData_le_coe_unbotD__7928e1bc829e (x : WithBot ℤ) (d : ℤ) : x ≤ ((x.unbotD d : ℤ) : WithBot ℤ) := by sorry

alias «Formalism».«MainNotions».«G».«symbolGeneratorData».«le_coe_unbotD'» := P2M_Formalism_MainNotions_G_symbolGeneratorData_le_coe_unbotD__7928e1bc829e
