-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.antiTrGL_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:57.962536+00:00
-- url     : https://prove2.me/submissions/ff5adc0a-2b5e-4f04-8dd6-d6a212a6cb04

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
import Theorems.hex_2c.hex_87.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_inv
import Theorems.hex_3c.hex_f7.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTr_entries_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution {x : GL (Fin 2) F} (hx : x ∈ integralGL F 2) :
    antiTrGL x ∈ integralGL F 2 := by
  obtain ⟨h1, h2⟩ := (mem_integralGL_iff F 2).1 hx
  refine (mem_integralGL_iff F 2).2 ⟨fun a b => antiTr_entries_mem h1 a b, fun a b => ?_⟩
  rw [← antiTrGL_inv]
  exact antiTr_entries_mem h2 a b
end GlobalTheory.CompanionTheory.LFUDom
