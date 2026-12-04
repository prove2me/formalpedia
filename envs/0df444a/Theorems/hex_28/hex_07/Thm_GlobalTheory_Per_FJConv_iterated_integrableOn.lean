-- Prove2me | Theorems.hex_28.hex_07.Thm_GlobalTheory_Per_FJConv_iterated_integrableOn
-- name    : GlobalTheory.Per.FJConv.iterated_integrableOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:32:30.263319+00:00
-- url     : https://prove2.me/theorems/2807e70a-f0f6-59f0-a01c-1bdf2c73bb3f
-- title:
--   FJConv: iterated integrable On
-- statement:
--   The FJConv construction uses the iterated integrable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicIteratedIntegrability.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicIteratedIntegrability.lean#L15-L29

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuousStatement
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FJConv

theorem GlobalTheory.Per.FJConv.iterated_integrableOn {G N : Type} [TopologicalSpace G] [FirstCountableTopology G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
    {μ : Measure G} {𝓕 : Set G} {ν : Measure N} {𝓝 : Set N} (hμ : μ 𝓕 ≠ ⊤) (hν : ν 𝓝 ≠ ⊤) {P : G → N → ℂ}
    (hP : Continuous fun q : G × N => P q.1 q.2) {M : ℝ} (hM : ∀ g n, ‖P g n‖ ≤ M) :
    (∀ g, IntegrableOn (P g) 𝓝 ν) ∧ IntegrableOn (fun g => ∫ n in 𝓝, P g n ∂ν) 𝓕 μ := by sorry
