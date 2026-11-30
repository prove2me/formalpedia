-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.avg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:32.473758+00:00
-- url     : https://prove2.me/submissions/cdd7bab9-5786-4d7f-80e2-70781ce1b1d5

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_fd.hex_05.Thm_GlobalTheory_FinGL_GGFree_mem_eig
import Theorems.hex_e2.hex_ef.Thm_GlobalTheory_FinGL_GGFree_mul_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ G V) (U : Subgroup G) [Fintype U] (χ : G → ℂ)
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u') (v : V) :
    avg τ U χ v ∈ eig τ U χ := by
  rw [mem_eig]
  intro g hg
  exact LinearMap.congr_fun (mul_avg τ U χ hmul g hg) v
end GlobalTheory.FinGL.GGFree
