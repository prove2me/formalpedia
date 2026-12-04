-- Prove2me | Theorems.hex_45.hex_43.Thm_P2M_GlobalTheory_OrdLoc_hl_isOpen__7261a63cd2ae
-- name    : P2M_GlobalTheory_OrdLoc_hl_isOpen__7261a63cd2ae
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:34.594598+00:00
-- url     : https://prove2.me/theorems/45436a2c-a9c9-52bc-873b-a187c8b97508
-- title:
--   P2 M Global Theory Ord Loc hl is Open  7261a63cd2ae: P2 M Global Theory Ord Loc hl is Open  7261a63cd2ae
-- statement:
--   The P2 M Global Theory Ord Loc hl is Open  7261a63cd2ae construction uses the P2 M Global Theory Ord Loc hl is Open  7261a63cd2ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ChosenFrobeniusIsFrobenius.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ChosenFrobeniusIsFrobenius.lean#L15-L20

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_f6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobDense
import Definitions.hex_6c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]

theorem P2M_GlobalTheory_OrdLoc_hl_isOpen__7261a63cd2ae (D : Dat3 l O) : IsOpen (D.HL : Set (GQ l)) := by sorry

alias «GlobalTheory».«OrdLoc».«hl_isOpen'» := P2M_GlobalTheory_OrdLoc_hl_isOpen__7261a63cd2ae
