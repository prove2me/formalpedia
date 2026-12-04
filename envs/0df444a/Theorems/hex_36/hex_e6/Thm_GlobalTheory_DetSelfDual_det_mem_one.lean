-- Prove2me | Theorems.hex_36.hex_e6.Thm_GlobalTheory_DetSelfDual_det_mem_one
-- name    : GlobalTheory.DetSelfDual.det_mem_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:40.807718+00:00
-- url     : https://prove2.me/theorems/36e61699-c430-5249-9548-6f29d94d9f0c
-- title:
--   Det Self Dual: det mem one
-- statement:
--   The Det Self Dual construction uses the det mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L38-L45

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [StarRing E] [NumberField E]

theorem GlobalTheory.DetSelfDual.det_mem_one {A : Matrix (Fin n) (Fin n) E} (h : ∀ i j, A i j ∈ (1 : Submodule (𝓞 E) E)) :
    A.det ∈ (1 : Submodule (𝓞 E) E) := by sorry
