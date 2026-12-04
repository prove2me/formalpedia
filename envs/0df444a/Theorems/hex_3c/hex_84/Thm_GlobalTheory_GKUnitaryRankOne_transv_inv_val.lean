-- Prove2me | Theorems.hex_3c.hex_84.Thm_GlobalTheory_GKUnitaryRankOne_transv_inv_val
-- name    : GlobalTheory.GKUnitaryRankOne.transv_inv_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:22:33.889564+00:00
-- url     : https://prove2.me/theorems/3c84416c-64e0-5b3f-935a-8e15d9d76346
-- title:
--   GKUnitary Rank One: transv inv val
-- statement:
--   The GKUnitary Rank One construction uses the transv inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L18-L19

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKUnitaryRankOne
variable {L : Type} [Field L]

theorem GlobalTheory.GKUnitaryRankOne.transv_inv_val {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : L) :
    (((transv i j hij c)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = 1 - Matrix.single i j c := by sorry
