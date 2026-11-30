-- Prove2me | Theorems.hex_35.hex_cd.Thm_Formalism_MainNotions_product_first_zeroth_parts_sum_upOperator_eq_card_pow_mul_sum
-- name    : Formalism.MainNotions.product_first_zeroth_parts.sum_upOperator_eq_card_pow_mul_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:02.76913+00:00
-- url     : https://prove2.me/theorems/35cd6661-215a-568b-ad7a-92519fead25b
-- title:
--   product first zeroth parts: sum up Operator eq card pow mul sum
-- statement:
--   The product first zeroth parts construction uses the sum up Operator eq card pow mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L206-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L206-L220

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}

theorem Formalism.MainNotions.product_first_zeroth_parts.sum_upOperator_eq_card_pow_mul_sum {k : Type} [Field k] [Fintype k] [DecidableEq k] {r : ℕ} (ψ : (Fin r → k) → ℂ) :
    trP (opU ψ) = (Fintype.card k : ℂ) ^ (r - 1) * trV ψ := by sorry
