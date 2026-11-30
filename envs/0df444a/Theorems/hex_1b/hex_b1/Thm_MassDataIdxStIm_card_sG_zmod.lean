-- Prove2me | Theorems.hex_1b.hex_b1.Thm_MassDataIdxStIm_card_sG_zmod
-- name    : MassDataIdxStIm.card_sG_zmod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:36.378643+00:00
-- url     : https://prove2.me/theorems/1bb170fd-9f77-5e5d-85da-33e7a14ade82
-- title:
--   Mass Data Idx St Im: card s G zmod
-- statement:
--   The Mass Data Idx St Im construction uses the card s G zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean#L87-L90

import Definitions.hex_75.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_Block31OfBlocks
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix
open Formalism.DoubleCosetMeasures (IsUpUni upUniG)
open Formalism.FourierDecayAlt.S3 Formalism.L2.SG.TypedSets
variable {A : Type} [CommRing A] {r k : ℕ}

theorem MassDataIdxStIm.card_sG_zmod (g : ℕ) [Fact g.Prime] (r k : ℕ) :
    Nat.card (sG (ZMod g) r k) = glkC k g * nnC r k g := by sorry
