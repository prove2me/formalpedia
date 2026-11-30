-- Prove2me | Theorems.hex_02.hex_64.Thm_Formalism_L2_DIV_du_transpose_dot
-- name    : Formalism.L2.DIV.du_transpose_dot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:12:14.177824+00:00
-- url     : https://prove2.me/theorems/02647d19-9075-5bb5-9eaa-42f0a25b7f70
-- title:
--   DIV: du transpose dot
-- statement:
--   The DIV construction uses the du transpose dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L347-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L347-L349

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.du_transpose_dot (A : Matrix (Fin n) (Fin n) K) (x z : Fin n → K) :
    (Aᵀ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (A *ᵥ z) := by sorry
