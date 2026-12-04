-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.exists_eich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:56:53.922851+00:00
-- url     : https://prove2.me/submissions/2af69dd4-5c59-471b-8221-7e2ed5d6e23e

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
import Theorems.hex_23.hex_98.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_hJ_conj_sym
import Theorems.hex_98.hex_fb.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_exists_of_hJ
import Theorems.hex_c7.hex_35.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_eich_hJ
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
theorem _root_.solution (u w : Fin n → ℂ) (huu : hJ ε u u = 0) (huw : hJ ε u w = 0) :
    ∃ s : Formalism.REAL.UJ ε, ∀ x, uMat s *ᵥ x = eichL ε u w (-(hJ ε w w) / 2) x := by
  have hκ : -(hJ ε w w) / 2 + conj (-(hJ ε w w) / 2) = -hJ ε w w := by
    have hr : conj (hJ ε w w) = hJ ε w w := (hJ_conj_sym ε w w).symm
    rw [map_div₀, map_neg, hr, map_ofNat]
    ring
  obtain ⟨s, hs⟩ := exists_of_hJ ε (LinearMap.toMatrix' (eichL ε u w (-(hJ ε w w) / 2))) (fun x y => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact eich_hJ ε u w _ huu huw hκ x y)
  exact ⟨s, fun x => by rw [hs, LinearMap.toMatrix'_mulVec]⟩
end Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
