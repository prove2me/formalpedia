-- Prove2me | Theorems.hex_3b.hex_7d.Thm_GlobalTheory_CompanionTheory_NilUnimod_conj_mem_nilSet
-- name    : GlobalTheory.CompanionTheory.NilUnimod.conj_mem_nilSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:00.196389+00:00
-- url     : https://prove2.me/theorems/3b7d3dfe-6011-559f-ba21-ff133c4b9251
-- title:
--   Nil Unimod: conj mem nil Set
-- statement:
--   The Nil Unimod construction uses the conj mem nil Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L190-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L190-L206

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NilUnimod.conj_mem_nilSet {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (g : G n)
    (h1 : ∀ v ∈ W₁, g.val *ᵥ v ∈ W₁) (h2 : ∀ v ∈ W₂, g.val *ᵥ v ∈ W₂)
    (h1' : ∀ v ∈ W₁, (g⁻¹).val *ᵥ v ∈ W₁) (h2' : ∀ v ∈ W₂, (g⁻¹).val *ᵥ v ∈ W₂)
    {u : G n} (hu : u ∈ nilSet W₁ W₂) : g * u * g⁻¹ ∈ nilSet W₁ W₂ := by sorry
