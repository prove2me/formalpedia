-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZcWords.shuffle_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:27:39.583134+00:00
-- url     : https://prove2.me/submissions/f4f9e8b4-e4d8-415b-800c-d6d114ed9e33

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_57.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightAntisymmetricEqStatement
import Definitions.hex_b9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEq
import Theorems.hex_26.hex_65.Thm_GlobalTheory_CompanionTheory_ZcWords_interleave_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZcWords
variable {α β : Type*}
namespace GlobalTheory.CompanionTheory.ZcWords
theorem _root_.solution (f : α → β) {us : List (List α)} {w : List α} (h : Comb.Shuffle us w) :
    Comb.Shuffle (us.map (List.map f)) (w.map f) := by
  induction h with
  | nil => exact .nil
  | cons _ hi ih => exact .cons ih (interleave_map f hi)
end GlobalTheory.CompanionTheory.ZcWords
