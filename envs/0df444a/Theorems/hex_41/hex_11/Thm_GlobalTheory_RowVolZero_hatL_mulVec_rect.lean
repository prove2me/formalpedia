-- Prove2me | Theorems.hex_41.hex_11.Thm_GlobalTheory_RowVolZero_hatL_mulVec_rect
-- name    : GlobalTheory.RowVolZero.hatL_mulVec_rect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:22:43.330597+00:00
-- url     : https://prove2.me/theorems/4111b3e0-8e2c-5fe8-bd0f-e4c7573bbd9a
-- title:
--   Row Vol Zero: hat L mul Vec rect
-- statement:
--   The Row Vol Zero construction uses the hat L mul Vec rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittRankZeroEmbeddingMemLatticeCongruenceIff.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittRankZeroEmbeddingMemLatticeCongruenceIff.lean#L86-L104

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittRankZeroEmbeddingMemLatticeCongruenceIff
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVolZero

theorem GlobalTheory.RowVolZero.hatL_mulVec_rect {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E))
    (Λ' : Submodule (𝓞 E) (Fin m → E)) (h : ∀ y ∈ Λ, M *ᵥ y ∈ Λ')
    (x : Fin n → TensorProduct F E (Formalism.L2.Herm.Af F)) (hx : x ∈ Formalism.L2.Herm.hatL (F := F) Λ) :
    M.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)) *ᵥ x ∈ Formalism.L2.Herm.hatL (F := F) Λ' := by sorry
