-- Prove2me | solution 1 for GlobalTheory.T.finite_place_minor_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:49.337911+00:00
-- url     : https://prove2.me/submissions/04d6fa80-2ba1-4209-96cb-9ad322ac3d8a

import Mathlib
import Definitions.hex_51.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBound
import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_de.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBoundStatement
import Theorems.hex_0d.hex_82.Thm_GlobalTheory_CompanionTheory_GodementH_absFin_minor_mul_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (v : Pl F) (X : GL ι (AE F E)) (κ : Matrix ι ι (AE F E)),
    (∀ i j, absFin F v (compFin F E v (κ i j)) ≤ 1) → ∀ f e : Fin n → ι,
    absFin F v (compFin F E v ((X.1 * κ).submatrix f e).det) ≤ htFin F v (Formalism.UG.bc (compFin F E v) X) ^ n := by
  first | exact @GlobalTheory.CompanionTheory.GodementH.absFin_minor_mul_le | exact GlobalTheory.CompanionTheory.GodementH.absFin_minor_mul_le | (intros; apply GlobalTheory.CompanionTheory.GodementH.absFin_minor_mul_le <;> assumption)
