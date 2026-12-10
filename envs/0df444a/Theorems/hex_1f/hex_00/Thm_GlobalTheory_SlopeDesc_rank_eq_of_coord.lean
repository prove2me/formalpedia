-- Prove2me | Theorems.hex_1f.hex_00.Thm_GlobalTheory_SlopeDesc_rank_eq_of_coord
-- name    : GlobalTheory.SlopeDesc.rank_eq_of_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:57:29.578858+00:00
-- url     : https://prove2.me/theorems/1f002ad9-f6f4-55ee-a68a-c0213cc9d596
-- title:
--   Slope Desc: rank eq of coord
-- statement:
--   The Slope Desc construction uses the rank eq of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean#L23-L51

import Mathlib
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open Filter
open scoped ENNReal
open GlobalTheory.CompHt

theorem GlobalTheory.SlopeDesc.rank_eq_of_coord {K K' V V' : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K' V'] (ι : K →+* K') (φ : V →ₛₗ[ι] V') {d : ℕ} (b : Fin d → K')
    (hb : ∀ x : K', ∃ a : Fin d → K, x = ∑ j, ι (a j) * b j)
    (hs : ∀ v', ∃ g : Fin d → V, v' = ∑ j, b j • φ (g j))
    (hi : ∀ g : Fin d → V, ∑ j, b j • φ (g j) = 0 → ∀ j, g j = 0) : Module.rank K' V' = Module.rank K V := by sorry
