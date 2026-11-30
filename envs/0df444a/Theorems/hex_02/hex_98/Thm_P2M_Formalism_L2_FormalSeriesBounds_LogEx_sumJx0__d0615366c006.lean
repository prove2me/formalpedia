-- Prove2me | Theorems.hex_02.hex_98.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0__d0615366c006
-- name    : P2M_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0__d0615366c006
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:37.975216+00:00
-- url     : https://prove2.me/theorems/02987faa-b3a6-53a7-a2dd-786404c83ade
-- title:
--   P2 M Formalism L2 Formal Series Bounds Log Ex sum Jx0  d0615366c006: P2 M Formalism L2 Formal Series Bounds Log Ex sum Jx0  d0615366c006
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Log Ex sum Jx0  d0615366c006 construction uses the P2 M Formalism L2 Formal Series Bounds Log Ex sum Jx0  d0615366c006 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L309-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L309-L311

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)

theorem P2M_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0__d0615366c006 (f : Fin d → PS C 1 d) (l : Fin d) :
    ∑ b, ev (n := 1) ![pt C d 0, 0] (pderiv C ((0 : Fin 2), l) (G.F b)) * f b = f l := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«LogEx».«sumJx0'» := P2M_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0__d0615366c006
