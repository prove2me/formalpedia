-- Prove2me | Theorems.hex_44.hex_58.Thm_Formalism_L2_Col_lamZ_zero
-- name    : Formalism.L2.Col.lamZ_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:39.438158+00:00
-- url     : https://prove2.me/theorems/44584c98-99cc-5653-9e92-dad65bca8157
-- title:
--   Col: lam Z zero
-- statement:
--   The Col construction uses the lam Z zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L86-L88

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)

theorem Formalism.L2.Col.lamZ_zero (u : Pr.Word) (τ : X.Tau) : lamZ W u τ 0 = W.aTop u τ := by sorry
