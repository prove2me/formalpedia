-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.iotaR_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:05:05.998477+00:00
-- url     : https://prove2.me/submissions/e7c6d55b-2206-46ca-a458-2b16afb2948c

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Theorems.hex_92.hex_42.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_dg_map
import Theorems.hex_91.hex_4c.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_exists_ratH
import Theorems.hex_c0.hex_8e.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_mem_HFinIn_iff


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
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution {u : HA R σ J} (hu : u ∈ HFinIn R σ J) : iotaR R σ J u ∈ ratP R σ J := by
  obtain ⟨g, rfl⟩ := exists_ratH R σ J u hu
  refine (mem_HFinIn_iff R σ (hypOne J) _).2
    ⟨dgGL (g : GL (Fin M) E), (dgGL_mem (s := (σ : E →+* E)) g.2).1, Units.ext ?_⟩
  exact dg_map (inclR R) _
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
