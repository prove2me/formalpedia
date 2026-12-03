-- Prove2me | Theorems.hex_07.hex_ad.Thm_Formalism_L2_Col_finite_between
-- name    : Formalism.L2.Col.finite_between
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:59:54.698385+00:00
-- url     : https://prove2.me/theorems/07ad64d5-7e16-55f8-90f2-f9b1c410a921
-- title:
--   Col: finite between
-- statement:
--   The Col construction uses the finite between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L918-L931
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L918-L931

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Pointwise

theorem Formalism.L2.Col.finite_between {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (A B : Submodule R W)
    (hfin : Finite (B ⧸ A.comap B.subtype)) : {M : Submodule R W | A ≤ M ∧ M ≤ B}.Finite := by sorry
