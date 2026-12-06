-- Prove2me | Theorems.hex_08.hex_94.Thm_GlobalTheory_Chain_IoLift_UImg_unitaryImage
-- name    : GlobalTheory.Chain.IoLift.UImg.unitaryImage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:16:26.791998+00:00
-- url     : https://prove2.me/theorems/0894ee0a-2deb-599d-be31-92c63910292e
-- title:
--   UImg: unitary Image
-- statement:
--   The UImg construction uses the unitary Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryImage.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryImage.lean#L131-L132

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_a9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryQuotient
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_a2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracket
import Definitions.hex_83.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH
open scoped TensorProduct InnerProductSpace Classical Kronecker
open GlobalTheory.Chain.IoLift
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.UImg
variable {p q : ℕ}

theorem GlobalTheory.Chain.IoLift.UImg.unitaryImage : ∀ p q r s : ℕ, UnitaryImage p q r s := by sorry
