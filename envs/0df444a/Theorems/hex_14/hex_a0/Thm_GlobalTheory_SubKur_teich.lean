-- Prove2me | Theorems.hex_14.hex_a0.Thm_GlobalTheory_SubKur_teich
-- name    : GlobalTheory.SubKur.teich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:04:22.296603+00:00
-- url     : https://prove2.me/theorems/14a051e8-31d4-40df-aa58-b1ebca9af19d
-- title:
--   Sub Kur: teich
-- statement:
--   The Sub Kur construction uses the teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedSubfieldCriterion.lean#L140-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedSubfieldCriterion.lean#L140-L191

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {l : ℕ} [Fact l.Prime]
variable (F : Subfield ℂ_[l]) (N : ℕ)

theorem GlobalTheory.SubKur.teich (hN : 0 < N) (G : Subfield ℂ_[l]) (hGc : IsClosed (G : Set ℂ_[l]))
    (hG : ∀ y ∈ G, ‖y‖ ≤ 1 → ‖y ^ (l ^ N) - y‖ ≤ ‖(l : ℂ_[l])‖) {x : ℂ_[l]} (hx : x ∈ G) (hx1 : ‖x‖ ≤ 1) :
    ∃ t ∈ G, t ∈ MaximalUnramifiedExtension l ∧ ‖x - t‖ ≤ ‖(l : ℂ_[l])‖ := by sorry
