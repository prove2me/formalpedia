-- Prove2me | Theorems.hex_2c.hex_c5.Thm_Formalism_L2_DIV_bc_descent_transLat
-- name    : Formalism.L2.DIV.bc_descent_transLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:05:41.165716+00:00
-- url     : https://prove2.me/theorems/2cc5e7f3-d34f-5be4-94ca-78b2d29e4b7a
-- title:
--   DIV: bc descent trans Lat
-- statement:
--   The DIV construction uses the bc descent trans Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L640-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L640-L652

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
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.bc_descent_transLat (lam : ι → DomWeight n) (T : Submodule (𝓞 K) (Pol K ι n)) (hfg : T.FG)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (F : Pol K ι n)
    (h : MvPolynomial.map j F ∈ transLat lam (bcPol j T) (fun τ => bcLat j (M τ))) : F ∈ transLat lam T M := by sorry
