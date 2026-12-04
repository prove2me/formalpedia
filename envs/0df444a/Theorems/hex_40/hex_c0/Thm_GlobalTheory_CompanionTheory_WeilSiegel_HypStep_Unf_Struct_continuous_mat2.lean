-- Prove2me | Theorems.hex_40.hex_c0.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_mat2
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.continuous_mat2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:28:18.162183+00:00
-- url     : https://prove2.me/theorems/40c061ab-da61-5b8b-b785-e298600e8543
-- title:
--   Struct: continuous mat2
-- statement:
--   The Struct construction uses the continuous mat2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L669-L682
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L669-L682

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.continuous_mat2 {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {f : X → Matrix (Fin (M + 2)) (Fin (M + 2)) A}
    (h00 : Continuous fun x => f x 0 0) (h01 : Continuous fun x => f x 0 1)
    (h10 : Continuous fun x => f x 1 0) (h11 : Continuous fun x => f x 1 1)
    (h0r : ∀ j : Fin M, Continuous fun x => f x 0 j.succ.succ)
    (h1r : ∀ j : Fin M, Continuous fun x => f x 1 j.succ.succ)
    (hr0 : ∀ i : Fin M, Continuous fun x => f x i.succ.succ 0)
    (hr1 : ∀ i : Fin M, Continuous fun x => f x i.succ.succ 1)
    (hrr : ∀ i j : Fin M, Continuous fun x => f x i.succ.succ j.succ.succ) : Continuous f := by sorry
