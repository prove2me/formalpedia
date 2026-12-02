-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EvBasicPf.ev_post
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:16:32.073618+00:00
-- url     : https://prove2.me/submissions/cb90bea3-f1d0-4818-b62f-69e504c91c40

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
theorem _root_.solution {J : Cx R} (m : I ⟶ J) (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s)
    (U : Scheme.{0}) (x : Sx E p U) :
    ev (α.comp (Cochain.ofHom m) (add_zero n)) p s h U x = Sec.map (m.f s) (ev α p s h U x) := by
  rw [ev_eq, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, ev_eq]; rfl
end LateralTheory.EtaleFoundations.EvBasicPf
