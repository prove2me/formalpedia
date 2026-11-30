-- Prove2me | Theorems.hex_46.hex_09.Thm_GlobalTheory_VDefo_isPush_iff_nonempty
-- name    : GlobalTheory.VDefo.isPush_iff_nonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:27.274135+00:00
-- url     : https://prove2.me/theorems/460929ed-115d-5b6e-ac55-06837c08ed57
-- title:
--   VDefo: is Push iff nonempty
-- statement:
--   The VDefo construction uses the is Push iff nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TruncQuotSymmTruncTensor.lean#L244-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TruncQuotSymmTruncTensor.lean#L244-L247

import Mathlib
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LubinTateDeformation
import Definitions.hex_73.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TruncQuotSymmTruncTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.VDefo
open GlobalTheory.VDiv GlobalTheory.PDiv
variable (p : ℕ) [Fact p.Prime] {O Or : Type} [CommRing O] [CommRing Or] [IsLocalRing Or]
  [Algebra O Or] (Hb : VarpiDivModule p O (ResidueField Or))
variable {p Hb}

theorem GlobalTheory.VDefo.isPush_iff_nonempty {S S' : Type} [CommRing S] [Algebra O S] [CommRing S'] [Algebra O S']
    {red : S →+* ResidueField Or} {red' : S' →+* ResidueField Or} {f : S →+* S'}
    {D : Defo p Hb S red} {D' : Defo p Hb S' red'} : IsPush f D D' ↔ Nonempty (Push f D D') := by sorry
