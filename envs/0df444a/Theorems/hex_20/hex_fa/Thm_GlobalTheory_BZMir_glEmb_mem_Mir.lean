-- Prove2me | Theorems.hex_20.hex_fa.Thm_GlobalTheory_BZMir_glEmb_mem_Mir
-- name    : GlobalTheory.BZMir.glEmb_mem_Mir
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:27:18.777808+00:00
-- url     : https://prove2.me/theorems/20fac7dc-6575-5eed-b866-9e093ff06036
-- title:
--   BZMir: gl Emb mem Mir
-- statement:
--   The BZMir construction uses the gl Emb mem Mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean#L128-L135

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep
open GlobalTheory GlobalTheory.BZMir
variable (k : Type) [Field k]

theorem GlobalTheory.BZMir.glEmb_mem_Mir (n : ℕ) (g : GL (Fin n) k) : glEmb k n g ∈ Mir k n := by sorry
