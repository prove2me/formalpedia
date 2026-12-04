-- Prove2me | Theorems.hex_44.hex_ad.Thm_GlobalTheory_DetSelfDual_exists_det_ne_zero
-- name    : GlobalTheory.DetSelfDual.exists_det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:09.479389+00:00
-- url     : https://prove2.me/theorems/44adc088-7206-5dde-923b-d6ed5bfe897f
-- title:
--   Det Self Dual: exists det ne zero
-- statement:
--   The Det Self Dual construction uses the exists det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L76-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L76-L92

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
omit [StarRing E]

theorem GlobalTheory.DetSelfDual.exists_det_ne_zero {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    ∃ A : Matrix (Fin n) (Fin n) E, (∀ j, A.col j ∈ N) ∧ A.det ≠ 0 := by sorry
