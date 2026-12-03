-- Prove2me | Theorems.hex_00.hex_df.Thm_Formalism_L2_Col_roundPk_inv
-- name    : Formalism.L2.Col.roundPk_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:22.427628+00:00
-- url     : https://prove2.me/theorems/00dfee1a-87d3-5caa-9af8-dec52627d55e
-- title:
--   Col: round Pk inv
-- statement:
--   The Col construction uses the round Pk inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L296-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L296-L300

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))

theorem Formalism.L2.Col.roundPk_inv (hst : ∀ (τ : X.Tau) (x : X.E), X.emb τ (star x) = star (X.emb τ x)) (ga : UF X.E n)
    (x y : VV X.K lam) :
    (roundPk X lam L).pair ((roundPk X lam L).rho ga x) ((roundPk X lam L).rho ga y) = (roundPk X lam L).pair x y := by sorry
