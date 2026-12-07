-- Prove2me | solution 1 for GlobalTheory.T.heisenberg_character_minus_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:52.062271+00:00
-- url     : https://prove2.me/submissions/c97b9ede-a159-44ae-8706-bc024cfb79b1

import Mathlib
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_0f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOneStatement
import Theorems.hex_3f.hex_f1.Thm_GlobalTheory_ArchHalfTurn_halfturn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (ι : Type) [Fintype ι], ∃ C : ℝ,
    ∀ x : ι → AF F, 0 < ∑ i, ∑ v : InfinitePlace F, ‖(x i).1 v‖ → ∃ (i : ι) (a : Ainf F), ψ (x i * GlobalTheory.HeisSchA.mk a 0) = -1 ∧
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace F a‖ * ∑ i, ∑ v : InfinitePlace F, ‖(x i).1 v‖ ≤ C := by
  first | exact @GlobalTheory.ArchHalfTurn.halfturn | exact GlobalTheory.ArchHalfTurn.halfturn | (intros; apply GlobalTheory.ArchHalfTurn.halfturn <;> assumption)
end _root_.GlobalTheory.T
