-- Prove2me | Theorems.hex_39.hex_69.Thm_Formalism_HermitianLatticeCounting_P_s5a4_sum_fiber
-- name    : Formalism.HermitianLatticeCounting.P.s5a4_sum_fiber
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:09:42.24912+00:00
-- url     : https://prove2.me/theorems/396984f3-ca27-48ea-abaf-e36a2b727405
-- title:
--   P: s5a4 sum fiber
-- statement:
--   The P construction uses the s5a4 sum fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/IntegerGroupLocalParametrization.lean#L638-L644
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/IntegerGroupLocalParametrization.lean#L638-L644

import Mathlib
import Definitions.hex_05.hex_8c.Def_Formalism_FlagUnipotentLattices_LatticeDeterminantIndexSq
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_40.hex_eb.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IntegerGroupLocalParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField nonZeroDivisors Finset
noncomputable section
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Formalism.HermitianLatticeCounting.LocalIntegralStructure Formalism.HermitianLatticeCounting.P.IntegralityLocalGlobal
set_option linter.all false

theorem Formalism.HermitianLatticeCounting.P.s5a4_sum_fiber {α κ : Type} [Fintype α] [Fintype κ] (f : α → κ) (F : κ → ℤ) :
    ∑ a, F (f a) = ∑ k, (Nat.card {a // f a = k} : ℤ) * F k := by sorry
