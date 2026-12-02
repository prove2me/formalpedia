-- Prove2me | Theorems.hex_05.hex_64.Thm_P2M_CrystallineSemistableComparison_Onto_FormCupProduct_comp___416d4679a8d6
-- name    : P2M_CrystallineSemistableComparison_Onto_FormCupProduct_comp___416d4679a8d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:23.738181+00:00
-- url     : https://prove2.me/theorems/056453b1-951c-5a3b-a9ea-3e9d3ccc82ef
-- title:
--   P2 M Crystalline Semistable Comparison Onto Form Cup Product comp   416d4679a8d6: P2 M Crystalline Semistable Comparison Onto Form Cup Product comp   416d4679a8d6
-- statement:
--   The P2 M Crystalline Semistable Comparison Onto Form Cup Product comp   416d4679a8d6 construction uses the P2 M Crystalline Semistable Comparison Onto Form Cup Product comp   416d4679a8d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L39-L43

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}

theorem P2M_CrystallineSemistableComparison_Onto_FormCupProduct_comp___416d4679a8d6 {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) {i j k : Fin (n + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (y : (s.obj i).obj.B) :
    (s.map (homOfLE hjk)).hom.φ ((s.map (homOfLE hij)).hom.φ y) = (s.map (homOfLE (hij.trans hjk))).hom.φ y := by sorry

alias «CrystallineSemistableComparison».«Onto».«FormCupProduct».«comp_φ» := P2M_CrystallineSemistableComparison_Onto_FormCupProduct_comp___416d4679a8d6
