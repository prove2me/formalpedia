-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFTrans.rtr_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:43.415583+00:00
-- url     : https://prove2.me/submissions/5bad6eb8-6d58-4138-97e1-6309b76a0802

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTrans
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFTrans
theorem _root_.solution (h : GL (Fin 3) F) {Φ : Matrix (Fin 2) (Fin 3) F → ℂ} (hΦ : Φ ∈ SB F) :
    rtr h Φ ∈ SB F := by
  obtain ⟨hl, hc⟩ := hΦ
  have hc' : HasCompactSupport (Φ ∘ rightMulHomeo h) :=
    hc.comp_homeomorph (rightMulHomeo h)
  refine ⟨?_, ?_⟩
  · have h1 : IsLocallyConstant (fun X : Matrix (Fin 2) (Fin 3) F =>
        Φ (X * (h : Matrix (Fin 3) (Fin 3) F))) :=
      hl.comp_continuous (Continuous.matrix_mul continuous_id continuous_const)
    exact h1.comp (fun z => mp (GeneralLinearGroup.det h) 1 * z)
  · exact HasCompactSupport.mul_left (f := fun _ => mp (GeneralLinearGroup.det h) 1) hc'
end GlobalTheory.CompanionTheory.LFTrans
