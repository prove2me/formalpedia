-- Prove2me | Theorems.hex_22.hex_c3.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtNormSquare_Kp_ram
-- name    : Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.Kp_ram
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:49:13.870848+00:00
-- url     : https://prove2.me/theorems/22c39949-1967-4a30-8369-97c3d12e5ddf
-- title:
--   Hilbert Schmidt Norm Square: Kp ram
-- statement:
--   The Hilbert Schmidt Norm Square construction uses the Kp ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/TraceConjTransposeMulSelf.lean#L336-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/TraceConjTransposeMulSelf.lean#L336-L339

import Definitions.hex_45.hex_59.Def_Formalism_SizeWindowBrackets_TraceSquareAndDiagBounds
import Definitions.hex_de.hex_85.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TraceConjTransposeMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare
noncomputable section
variable {ι : Type} [Fintype ι] {D : ℕ} {d r : ι → ℕ}

theorem Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.Kp_ram (B : ∀ u, Matrix (Fin D) (Fin (d u)) ℂ) (V : ∀ u, Matrix (Fin (d u)) (Fin (r u)) ℂ)
    (ga : ι → ℝ) (u u' : ι) : Kp (Bram B V) ga u u' = (V u)ᴴ * Kp B ga u u' * V u' := by sorry
