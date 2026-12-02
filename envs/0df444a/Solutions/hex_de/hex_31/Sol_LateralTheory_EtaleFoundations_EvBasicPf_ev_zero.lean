-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EvBasicPf.ev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:16:36.153544+00:00
-- url     : https://prove2.me/submissions/c899c478-f3d7-46b7-8c2f-3ffb7d3e4b3d

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
import Theorems.hex_e3.hex_e5.Thm_LateralTheory_KummerTheory_AW_ev_eq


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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvBasicPf
variable {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ}
open LateralTheory.KummerTheory.AW
namespace LateralTheory.EtaleFoundations.EvBasicPf
theorem _root_.solution (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by
  rw [ev_eq, Cochain.zero_v, comp_zero]
  exact map_zero (AddMonoidHom.mk' (fun φ : _ ⟶ I.X s => Sec.map φ (freeGen R _ U x)) (fun _ _ => rfl))
end LateralTheory.EtaleFoundations.EvBasicPf
