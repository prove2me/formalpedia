-- Prove2me | Theorems.hex_2c.hex_09.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_eig_int
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.eig_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:21.329586+00:00
-- url     : https://prove2.me/theorems/2c09aa41-0401-57d4-a94a-3b31b002ffc2
-- title:
--   Row Tie PKey: eig int
-- statement:
--   The Row Tie PKey construction uses the eig int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDef.lean#L54-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDef.lean#L54-L88

import Definitions.hex_9a.hex_33.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLie
import Definitions.hex_6c.hex_8d.Def_Lemmata_PowMulVecEigen_PowMulVecEig
import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.eig_int {n : ℕ} (A : Matrix (Fin n) (Fin n) C) (hA : ∀ i j, V.Ge 0 (A i j)) (w : Fin n → C) (hw : w ≠ 0)
    (lam : C) (h : Matrix.mulVec A w = lam • w) : V.Ge 0 lam := by sorry
