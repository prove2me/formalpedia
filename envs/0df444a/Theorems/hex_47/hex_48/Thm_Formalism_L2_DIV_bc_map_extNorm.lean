-- Prove2me | Theorems.hex_47.hex_48.Thm_Formalism_L2_DIV_bc_map_extNorm
-- name    : Formalism.L2.DIV.bc_map_extNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:58.431764+00:00
-- url     : https://prove2.me/theorems/47485f1a-7068-53f6-81be-5ea2ea2f2157
-- title:
--   DIV: bc map ext Norm
-- statement:
--   The DIV construction uses the bc map ext Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L173-L179

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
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

theorem Formalism.L2.DIV.bc_map_extNorm {K K' : Type} [Field K] [StarRing K] [Field K'] [StarRing K'] (j : K →+* K')
    (hj : ∀ x, j (star x) = star (j x)) {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) :
    j (extNorm K lam) = extNorm K' lam := by sorry
