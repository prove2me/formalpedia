-- Prove2me | Theorems.hex_28.hex_0e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Ann_annihilator_eq_8e73483581b2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Ann_annihilator_eq_8e73483581b2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:10:50.261658+00:00
-- url     : https://prove2.me/theorems/280ebd81-3fed-55fc-a381-2c9a16bb7de8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Ann annihilator eq 8e73483581b2: P2 M Global Theory Companion Theory Hypotheses  One V Ann annihilator eq 8e73483581b2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Ann annihilator eq 8e73483581b2 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Ann annihilator eq 8e73483581b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterOrthogonalIsRational.lean#L198-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterOrthogonalIsRational.lean#L198-L235

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_8c.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterArchimedeanFormStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Definitions.hex_43.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterOrthogonalIsRational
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Ann

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Ann_annihilator_eq_8e73483581b2 : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ x : AF F, (∀ t : F, ψ (algebraMap F (AF F) t * x) = 1) → ∃ c : F, x = algebraMap F (AF F) c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Ann».«annihilator_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Ann_annihilator_eq_8e73483581b2
