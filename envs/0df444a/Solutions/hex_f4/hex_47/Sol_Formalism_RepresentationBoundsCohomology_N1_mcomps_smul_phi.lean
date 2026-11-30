-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_smul_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:47.903218+00:00
-- url     : https://prove2.me/submissions/4b814c3d-b667-40a0-ac35-9a15b8cce0c6

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution (s : A) {x : D} (hx : MComps ε Φ N'' ℓ x) :
    MComps ε Φ N'' ℓ (φA s • x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨fun j => s • m j, fun j => N''.smul_mem s (hm j), ?_⟩
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hΦ, smul_comm]
end Formalism.RepresentationBoundsCohomology.N1
