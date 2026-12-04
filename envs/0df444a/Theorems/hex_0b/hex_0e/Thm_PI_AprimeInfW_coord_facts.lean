-- Prove2me | Theorems.hex_0b.hex_0e.Thm_PI_AprimeInfW_coord_facts
-- name    : PI.AprimeInfW.coord_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:17:03.816002+00:00
-- url     : https://prove2.me/theorems/0b0e144c-5db5-5b2a-974c-9b35671db0db
-- title:
--   Aprime Inf W: coord facts
-- statement:
--   The Aprime Inf W construction uses the coord facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceCh.lean#L38-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceCh.lean#L38-L67

import Mathlib
import Definitions.hex_65.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpDens
import Definitions.hex_6b.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiCoord
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix

theorem PI.AprimeInfW.coord_facts {ι V : Type} [Fintype ι] [Fintype V] {n : ℕ} {α : V → Type} [∀ v, Fintype (α v)]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] (V → Matrix (Fin n) (Fin n) ℂ)) (Q : V → Matrix (Fin n) (Fin n) ℂ → Prop)
    (L₀ : ∀ v, EuclideanSpace ℝ (α v) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (P₀ : ∀ v, Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (α v))
    (h1 : ∀ v z, P₀ v (L₀ v z) = z) (h2 : ∀ v M, Q v M → L₀ v (P₀ v M) = M) (h3 : ∀ v z, Q v (L₀ v z))
    (h4 : ∀ v z, frob (L₀ v z) = ‖z‖ ^ 2) (hLQ : ∀ x v, Q v (L x v))
    (hLn : ∀ x, ∑ v, frob (L x v) = ‖x‖ ^ 2) (hLs : ∀ M : V → Matrix (Fin n) (Fin n) ℂ, (∀ v, Q v (M v)) → ∃ x, L x = M) :
    let Tx : EuclideanSpace ℝ ι →ₗ[ℝ] (∀ v, EuclideanSpace ℝ (α v)) :=
      LinearMap.pi fun v => (P₀ v).comp ((LinearMap.proj v).comp L)
    Function.Bijective Tx ∧ (∀ x, ∑ v, ‖Tx x v‖ ^ 2 = ‖x‖ ^ 2) := by sorry
