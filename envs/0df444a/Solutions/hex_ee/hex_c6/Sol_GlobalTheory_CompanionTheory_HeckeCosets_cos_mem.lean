-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.cos_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:44.357535+00:00
-- url     : https://prove2.me/submissions/92e029db-d2c2-45e7-8a2c-fc01f4f80160

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_CompanionTheory_HeckeCosets_mem_integer_iff
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_CompanionTheory_HeckeCosets_of2
import Theorems.hex_8b.hex_6b.Thm_GlobalTheory_CompanionTheory_HeckeCosets_upm_val
import Theorems.hex_a0.hex_a3.Thm_GlobalTheory_CompanionTheory_HeckeCosets_hecke_diagonal_val
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.HeckeCosets
theorem _root_.solution {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) (i : Option B) :
    ∀ a b, (cos ϖ (i.map Subtype.val)) a b ∈ 𝒪[F] := by
  have hϖ : (ϖ : F) ∈ 𝒪[F] := by
    rw [mem_integer_iff ϖ.ne_zero, hR.1]
    norm_num
  rcases i with _ | ⟨β, hβ⟩
  · intro a b
    change (dg2 1 ϖ : Matrix (Fin 2) (Fin 2) F) a b ∈ 𝒪[F]
    rw [hecke_diagonal_val]
    exact of2 (one_mem _) (zero_mem _) (zero_mem _) hϖ a b
  · intro a b
    change (upm ϖ β : Matrix (Fin 2) (Fin 2) F) a b ∈ 𝒪[F]
    rw [upm_val]
    exact of2 hϖ (hR.2.1 β hβ) (zero_mem _) (one_mem _) a b
end GlobalTheory.CompanionTheory.HeckeCosets
