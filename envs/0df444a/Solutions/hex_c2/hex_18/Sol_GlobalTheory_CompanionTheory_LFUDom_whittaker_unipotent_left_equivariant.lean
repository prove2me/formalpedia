-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.whittaker_unipotent_left_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:45.930351+00:00
-- url     : https://prove2.me/submissions/0197825a-bf98-46bb-89e9-ad7654371eee

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHolds
import Theorems.hex_d2.hex_7d.Thm_GlobalTheory_CompanionTheory_LFUDom_compChar_eq_one_of_isStd
import Theorems.hex_a1.hex_9a.Thm_GlobalTheory_CompanionTheory_LFUDom_uni2_mem_unipotent
import Theorems.hex_60.hex_3b.Thm_GlobalTheory_CompanionTheory_LFUDom_superdiagSum_uni2
import Theorems.hex_aa.hex_35.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_left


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
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
    Ad3.IsStd ψ → ∀ (ν : Fˣ →* ℂˣ) (y : F) (g : GL (Fin 2) F),
      Ad3.LFS.s2 ψ ν (Ad3.uni2 y * g) = ((ψ y : Circle) : ℂ) * Ad3.LFS.s2 ψ ν g := by
  intro F _ _ _ _ _ _ ψ hψ ν y g
  unfold Ad3.LFS.s2
  rw [sphericalWhittaker_mul_left (compChar_eq_one_of_isStd hψ) _ (uni2_mem_unipotent y) g,
    Whittaker.psiN, superdiagSum_uni2]
  rfl
end GlobalTheory.CompanionTheory.LFUDom
