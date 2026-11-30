-- Prove2me | Theorems.hex_27.hex_28.Thm_Formalism_L2_DIV_pb_pairB_frames
-- name    : Formalism.L2.DIV.pb_pairB_frames
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:05:42.013864+00:00
-- url     : https://prove2.me/theorems/2728ab91-e00a-53da-84b6-821028bf0b74
-- title:
--   DIV: pb pair B frames
-- statement:
--   The DIV construction uses the pb pair B frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L114-L117

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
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
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.pb_pairB_frames (lam : ι → DomWeight n) (B : ι → GL (Fin n) K) (x y : Pol K ι n) :
    pairB lam (actP lam (invTrK B)⁻¹ x) (actP lam B⁻¹ y) = pairB lam x y := by sorry
