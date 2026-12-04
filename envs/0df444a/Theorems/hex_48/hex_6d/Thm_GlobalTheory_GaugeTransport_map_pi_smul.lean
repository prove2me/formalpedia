-- Prove2me | Theorems.hex_48.hex_6d.Thm_GlobalTheory_GaugeTransport_map_pi_smul
-- name    : GlobalTheory.GaugeTransport.map_pi_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:37.562594+00:00
-- url     : https://prove2.me/theorems/486d13a3-dfd0-53d9-9c89-7a4a6983d549
-- title:
--   Gauge Transport: map pi smul
-- statement:
--   The Gauge Transport construction uses the map pi smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L151-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L151-L162

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport

theorem GlobalTheory.GaugeTransport.map_pi_smul {ι ι' : Type} [Fintype ι] [Fintype ι'] {α : ι → Type} {α' : ι' → Type}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (α' i)] (μ : ∀ i, Measure (α i))
    (μ' : ∀ i, Measure (α' i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (μ' i)] (c : ι → ℝ≥0) (c' : ι' → ℝ≥0)
    (τ : ι ≃ ι') (T : ∀ i, α' (τ i) ≃ᵐ α i) (hT : ∀ i, (c' (τ i) • μ' (τ i)).map (T i) = c i • μ i) :
    ∃ Φ : (∀ i, α' i) ≃ᵐ (∀ i, α i), (∀ g i, Φ g i = T i (g (τ i))) ∧
      ((∏ i, c' i) • Measure.pi μ').map Φ = (∏ i, c i) • Measure.pi μ := by sorry
