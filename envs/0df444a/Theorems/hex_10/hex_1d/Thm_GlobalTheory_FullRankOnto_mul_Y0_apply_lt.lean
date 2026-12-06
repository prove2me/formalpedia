-- Prove2me | Theorems.hex_10.hex_1d.Thm_GlobalTheory_FullRankOnto_mul_Y0_apply_lt
-- name    : GlobalTheory.FullRankOnto.mul_Y0_apply_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:06:37.485353+00:00
-- url     : https://prove2.me/theorems/101dbd6e-6bef-562a-8b24-b8b4077838bf
-- title:
--   Full Rank Onto: mul Y0 apply lt
-- statement:
--   The Full Rank Onto construction uses the mul Y0 apply lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L27-L32

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d

theorem GlobalTheory.FullRankOnto.mul_Y0_apply_lt {β : Type*} [Fintype β] (A : Matrix β (Fin n) k) (i : β) (j : Fin d)
    (hj : (j : ℕ) < d - n) : (A * Yo) i j = 0 := by sorry
