-- Prove2me | Theorems.hex_29.hex_73.Thm_Formalism_L2_DIV_ps_gram_det_ne
-- name    : Formalism.L2.DIV.ps_gram_det_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:37:39.12305+00:00
-- url     : https://prove2.me/theorems/2973c69b-2952-4f16-84d2-f396ec1c5742
-- title:
--   DIV: ps gram det ne
-- statement:
--   The DIV construction uses the ps gram det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L135-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L135-L194

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem Formalism.L2.DIV.ps_gram_det_ne {σ κ : Type} [Fintype κ] [DecidableEq κ] (q : κ → MvPolynomial σ ℚ)
    (hq : LinearIndependent ℚ q) : (Matrix.of fun i j => Formalism.GradedWeylDivisibility.fockQ (q i) (q j)).det ≠ 0 := by sorry
