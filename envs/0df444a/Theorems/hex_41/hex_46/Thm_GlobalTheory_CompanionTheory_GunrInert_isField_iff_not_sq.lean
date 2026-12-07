-- Prove2me | Theorems.hex_41.hex_46.Thm_GlobalTheory_CompanionTheory_GunrInert_isField_iff_not_sq
-- name    : GlobalTheory.CompanionTheory.GunrInert.isField_iff_not_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:51.410895+00:00
-- url     : https://prove2.me/theorems/4146dd51-a131-5d39-892f-c3a06f6a4c4e
-- title:
--   Gunr Inert: is Field iff not sq
-- statement:
--   The Gunr Inert construction uses the is Field iff not sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L24-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L24-L56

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

theorem GlobalTheory.CompanionTheory.GunrInert.isField_iff_not_sq {Δ : A} {D : K} (hsq : Δ * Δ = algebraMap K A D)
    (hind : ∀ X Y : K, algebraMap K A X + algebraMap K A Y * Δ = 0 → X = 0 ∧ Y = 0)
    (hsp : ∀ a : A, ∃ X Y : K, a = algebraMap K A X + algebraMap K A Y * Δ) :
    IsField A ↔ ¬ ∃ c : K, c * c = D := by sorry
