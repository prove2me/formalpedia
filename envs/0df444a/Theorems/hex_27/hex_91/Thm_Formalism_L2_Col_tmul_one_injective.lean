-- Prove2me | Theorems.hex_27.hex_91.Thm_Formalism_L2_Col_tmul_one_injective
-- name    : Formalism.L2.Col.tmul_one_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:55.945151+00:00
-- url     : https://prove2.me/theorems/27917dfb-fe12-5d15-829b-27c9194a5f06
-- title:
--   Col: tmul one injective
-- statement:
--   The Col construction uses the tmul one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L393-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L393-L394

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
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}

theorem Formalism.L2.Col.tmul_one_injective : Function.Injective (fun v : V => (1 : L) ⊗ₜ[K] v) := by sorry
