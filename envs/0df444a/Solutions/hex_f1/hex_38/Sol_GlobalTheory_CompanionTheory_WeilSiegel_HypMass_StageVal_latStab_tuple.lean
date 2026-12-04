-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal.latStab_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:55:59.324532+00:00
-- url     : https://prove2.me/submissions/444b0797-4b4a-4a56-9ddf-7b1cdcd74bd3

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_82.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasures
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_5a.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingLatticeMeasure
import Theorems.hex_3d.hex_be.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_StageVal_mem_latV_iff_col
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal
theorem _root_.solution (σ : E →ₐ[F] E) {d M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) {k : HA (Fv F v) σ J}
    (hk : latStab σ J b v k) (X : Fin n → Fin M → Fv F v ⊗[F] E) :
    actW (Fv F v) σ J k X ∈ latV b v ↔ X ∈ latV b v := by
  rw [mem_latV_iff_col, mem_latV_iff_col (X := X)]
  exact forall_congr' fun p => hk fun _ => X p
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal
