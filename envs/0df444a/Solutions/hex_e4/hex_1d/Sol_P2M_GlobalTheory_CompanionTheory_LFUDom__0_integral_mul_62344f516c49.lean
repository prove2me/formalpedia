-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LFUDom__0_integral_mul_62344f516c49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:08:03.84476+00:00
-- url     : https://prove2.me/submissions/cabc738d-b09b-424b-a178-69c107e3fcb4

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
import Theorems.hex_ec.hex_25.Thm_GlobalTheory_CompanionTheory_LFUDom_mul_integral_of_integral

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
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (κ : GL (Fin 2) F) (hκ : κ ∈ integralGL F 2)
    (X : Matrix (Fin 2) (Fin 3) F) :
    Ad3.LFS.Φ0 F ((κ : Matrix (Fin 2) (Fin 2) F) * X) = Ad3.LFS.Φ0 F X := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff F 2).1 hκ
  have hiff : (∀ i j, ((κ : Matrix (Fin 2) (Fin 2) F) * X) i j ∈ 𝒪[F]) ↔
      ∀ i j, X i j ∈ 𝒪[F] := by
    refine ⟨fun h => ?_, mul_integral_of_integral _ _ h1⟩
    have hk : ((κ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        ((κ : Matrix (Fin 2) (Fin 2) F) * X) = X := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have := mul_integral_of_integral _ _ h2 h
    rwa [hk] at this
  unfold Ad3.LFS.Φ0
  by_cases hX : ∀ i j, X i j ∈ 𝒪[F]
  · rw [Set.indicator_of_mem (by exact hiff.2 hX), Set.indicator_of_mem (by exact hX)]
    rfl
  · rw [Set.indicator_of_notMem (by exact fun h => hX (hiff.1 h)), Set.indicator_of_notMem (by exact hX)]
end GlobalTheory.CompanionTheory.LFUDom
