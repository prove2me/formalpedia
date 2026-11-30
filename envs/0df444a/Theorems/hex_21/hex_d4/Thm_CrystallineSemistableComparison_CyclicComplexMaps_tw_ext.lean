-- Prove2me | Theorems.hex_21.hex_d4.Thm_CrystallineSemistableComparison_CyclicComplexMaps_tw_ext
-- name    : CrystallineSemistableComparison.CyclicComplexMaps.tw_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:46.087379+00:00
-- url     : https://prove2.me/theorems/21d43fbc-6521-4c66-9774-959b69ef5f66
-- title:
--   Cyclic Complex Maps: tw ext
-- statement:
--   The Cyclic Complex Maps construction uses the tw ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean#L43-L54

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC

theorem CrystallineSemistableComparison.CyclicComplexMaps.tw_ext {Q : ℕ} {i : ℤ} {G : Shv (ZMod Q)} (f g : tw Q i ⟶ G)
    (h : ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)), Sec.map f (twGen i ζ) = Sec.map g (twGen i ζ)) : f = g := by sorry
