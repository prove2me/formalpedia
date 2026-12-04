-- Prove2me | Theorems.hex_35.hex_82.Thm_GlobalTheory_SympChangeGen_exists_sym_isUnit
-- name    : GlobalTheory.SympChangeGen.exists_sym_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:05:47.714679+00:00
-- url     : https://prove2.me/theorems/35821d36-4d01-516c-990a-18a7d2aab0f9
-- title:
--   Symp Change Gen: exists sym is Unit
-- statement:
--   The Symp Change Gen construction uses the exists sym is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedByElementary.lean#L52-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedByElementary.lean#L52-L116

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChangeGen
open Matrix GlobalTheory.SympChange
variable {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.SympChangeGen.exists_sym_isUnit (a c : Matrix κ κ K) (hs : aᵀ * c = cᵀ * a)
    (hinj : ∀ x, a *ᵥ x = 0 → c *ᵥ x = 0 → x = 0) :
    ∃ T : Matrix κ κ K, Tᵀ = T ∧ IsUnit (a + T * c).det := by sorry
