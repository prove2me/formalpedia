-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.isOpen_free
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:22.825552+00:00
-- url     : https://prove2.me/submissions/c09f2d78-440d-47ab-854a-cde9069ef0b8

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Definitions.hex_08.hex_bc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FibreFamilySmul
import Definitions.hex_7e.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqZeroOfSetIntegral
import Definitions.hex_dd.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensAll
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Theorems.hex_ec.hex_23.Thm_PI_VolStabSW_TensAllW_isOpen_linIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
open GlobalTheory.CompanionTheory.SW.Scale
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {d : ℕ} (b : Module.Basis (Fin d) F E) [Module.Finite F E] (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] (hR : IsLocR R) (hL : PI.VolStabSW.TensAllW.LIP R) {n M : ℕ} :
    IsOpen {X : Fin n → Fin M → R ⊗[F] E | LinearIndependent (R ⊗[F] E) X} := by
  obtain ⟨r1, r2, r3, r4, -, -, r7, -⟩ := hR
  have hU : IsOpen {r : R | IsUnit r} := by
    have : {r : R | IsUnit r} = Set.range (Units.val : Rˣ → R) := by
      ext r
      rfl
    rw [this]
    exact r7.isOpen_range
  exact PI.VolStabSW.TensAllW.isOpen_linIndep b R hU hL
