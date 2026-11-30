-- Prove2me | Theorems.hex_16.hex_e9.Thm_GlobalTheory_Mem_Top_TamePow_four_mul_root_lt
-- name    : GlobalTheory.Mem.Top.TamePow.four_mul_root_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:17:56.569126+00:00
-- url     : https://prove2.me/theorems/16e98d9c-41e0-54a8-95e9-c95f69b9479d
-- title:
--   Tame Pow: four mul root lt
-- statement:
--   The Tame Pow construction uses the four mul root lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FourMulRootLt.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FourMulRootLt.lean#L9-L34

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PowEqOfPartEq
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TamePow

theorem GlobalTheory.Mem.Top.TamePow.four_mul_root_lt {m k g : ℝ} (hm : 2 ≤ m) (hk : m + 3 ≤ k) (hg : k ^ 8 ≤ g) :
    4 * m * g ^ ((1 : ℝ) / 4) < g - 1 := by sorry
