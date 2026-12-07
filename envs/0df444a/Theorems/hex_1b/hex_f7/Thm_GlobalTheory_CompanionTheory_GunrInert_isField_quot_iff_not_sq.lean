-- Prove2me | Theorems.hex_1b.hex_f7.Thm_GlobalTheory_CompanionTheory_GunrInert_isField_quot_iff_not_sq
-- name    : GlobalTheory.CompanionTheory.GunrInert.isField_quot_iff_not_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:52.139694+00:00
-- url     : https://prove2.me/theorems/1bf7146a-f346-5e3b-b4a4-457a259a2d87
-- title:
--   Gunr Inert: is Field quot iff not sq
-- statement:
--   The Gunr Inert construction uses the is Field quot iff not sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L107-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L107-L211

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInert
open PositivityTheory.PfSWUS.Loc
variable {K A : Type} [NormedField K] [IsUltrametricDist K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.GunrInert.isField_quot_iff_not_sq (S : Subring A) {Δ : A} {D ϖ : K} (hsq : Δ * Δ = algebraMap K A D)
    (hind : ∀ X Y : K, algebraMap K A X + algebraMap K A Y * Δ = 0 → X = 0 ∧ Y = 0)
    (hsp : ∀ a : A, ∃ X Y : K, a = algebraMap K A X + algebraMap K A Y * Δ)
    (hS : ∀ X Y : K, algebraMap K A X + algebraMap K A Y * Δ ∈ S ↔ ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1)
    (hD : ‖D‖ = 1) (hϖ1 : ‖ϖ‖ < 1) (hdv : ∀ x : K, ‖x‖ < 1 → ∃ y : K, ‖y‖ ≤ 1 ∧ x = y * ϖ)
    (hroot : ∀ u : K, ‖u - 1‖ < 1 → ∃ z : K, z ^ 2 = u) (hϖ : algebraMap K A ϖ ∈ S) :
    IsField (S ⧸ lev (⟨_, hϖ⟩ : S) 1) ↔ ¬ ∃ c : K, c * c = D := by sorry
