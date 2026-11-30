-- Prove2me | solution 1 for LateralTheory.E.LeafEvMkPf.LeafEvMk_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:05:12.724708+00:00
-- url     : https://prove2.me/submissions/59203af3-c7bd-4c1c-96ae-9eec57ef1e9d

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_db.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LeafEvMkPf
import Theorems.hex_0c.hex_b2.Thm_LateralTheory_E_LeafEvMkPf_shLift_gen
import Theorems.hex_47.hex_d2.Thm_LateralTheory_E_LeafEvMkPf_comp_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafEvMkPf
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace LateralTheory.E.LeafEvMkPf
theorem _root_.solution : LateralTheory.E.ChernClassExistence.LeafEvMk := by
  intro R _ E I n a ha
  refine ⟨Cochain.mk fun i j hij => if hi : i ≤ 0 then
      eqToHom (congrArg (fun k => ((chains R).obj E).X k) (by omega : i = -(((-i).toNat : ℕ) : ℤ))) ≫
        comp a ha ((-i).toNat) j (by omega) else 0, ?_⟩
  intro p s h U x
  unfold ev
  rw [Cochain.mk_v, dif_pos (by omega), comp_key a ha p _ (by omega) s h]
  exact shLift_gen _ _ U x
end LateralTheory.E.LeafEvMkPf
