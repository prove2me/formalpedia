-- Prove2me | Theorems.hex_23.hex_4b.Thm_GlobalTheory_CompanionTheory_RelKill_res_cup_top
-- name    : GlobalTheory.CompanionTheory.RelKill.res_cup_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:51.56035+00:00
-- url     : https://prove2.me/theorems/234bb34b-9b90-5998-8625-2eb67e254443
-- title:
--   Rel Kill: res cup top
-- statement:
--   The Rel Kill construction uses the res cup top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L56-L59

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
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
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}

theorem GlobalTheory.CompanionTheory.RelKill.res_cup_top (P : CH.Pairing F₁ F₂ F₃) (V : ObjectProperty C) {p n m : ℕ} (h : p + n = m)
    (b : CH.Cn F₁ p) (x : CH.Cn F₂ n) :
    (CH.Mor.restrict F₃ V.ι).pullC m (P.cupC h b x) =
      (pairU P V).cupC h ((CH.Mor.restrict F₁ V.ι).pullC p b) ((CH.Mor.restrict F₂ V.ι).pullC n x) := by sorry
