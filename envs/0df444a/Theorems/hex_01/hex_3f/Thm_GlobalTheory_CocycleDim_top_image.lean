-- Prove2me | Theorems.hex_01.hex_3f.Thm_GlobalTheory_CocycleDim_top_image
-- name    : GlobalTheory.CocycleDim.top_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:39:54.673961+00:00
-- url     : https://prove2.me/theorems/013ff68c-ff8a-5b4f-b1b1-4683c45d3e21
-- title:
--   Cocycle Dim: top image
-- statement:
--   The Cocycle Dim construction uses the top image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/FinrankCocyclesEqCrysAddDualInvOfPositive.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/FinrankCocyclesEqCrysAddDualInvOfPositive.lean#L33-L35

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_71.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateRat
import Definitions.hex_a5.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosBasic
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_f4.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_FinrankCocyclesEqCrysAddDualInvOfPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CocycleDim

theorem GlobalTheory.CocycleDim.top_image {E M : Type} [Field E] [AddCommGroup M] [Module E M] (B Z : Submodule E M) :
    (Z.comap Z.subtype).map (B.comap Z.subtype).mkQ = ⊤ := by sorry
