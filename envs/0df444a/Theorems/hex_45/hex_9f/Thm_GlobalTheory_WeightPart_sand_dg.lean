-- Prove2me | Theorems.hex_45.hex_9f.Thm_GlobalTheory_WeightPart_sand_dg
-- name    : GlobalTheory.WeightPart.sand_dg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:02:10.303697+00:00
-- url     : https://prove2.me/theorems/459f196b-207a-5bac-8d67-816e1f20e363
-- title:
--   Weight Part: sand dg
-- statement:
--   The Weight Part construction uses the sand dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightPreservingPartNonLoweringUnit.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightPreservingPartNonLoweringUnit.lean#L27-L46

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
open GlobalTheory GlobalTheory.WeightPart
variable {S ι : Type} [Ring S] [Fintype ι] {ε : ι → S} {w : ι → ℤ}

theorem GlobalTheory.WeightPart.sand_dg (he : CompleteOrthogonalIdempotents ε) (x : S) (a b : ι) :
    ε a * dg ε w x * ε b = if w a = w b then ε a * x * ε b else 0 := by sorry
