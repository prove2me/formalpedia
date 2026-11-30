-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_good___cddc2f6e77f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:05.665031+00:00
-- url     : https://prove2.me/submissions/b7a370a0-6a62-45ff-90ba-3f5402ff0787

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_a7.hex_26.Thm_P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution (hπ : ∀ n (s : Sx (hoc Z) (n+1) T) i, π n (((hoc Z).δ i).app T s) = π (n+1) s)
    {n : ℕ} {s : Sx (hoc Z) (n+1) T} (h : Good Z f π e s) (i : Fin (n+2)) : Good Z f π e (((hoc Z).δ i).app T s) := by
  unfold Good
  rw [hπ, rs_δ]
  exact ⟨h.some ≫ (ch Z (rs Z f s)).map (homOfLE (Fin.zero_le _))⟩
end UpperTheory.Cb.ConeDifferentials
