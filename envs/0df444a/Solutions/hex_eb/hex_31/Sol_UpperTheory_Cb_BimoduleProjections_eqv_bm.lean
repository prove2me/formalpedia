-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.eqv_bm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:22.82656+00:00
-- url     : https://prove2.me/submissions/a705fee1-89e0-4808-b3c1-c8cb7668bc94

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_ff.hex_01.Thm_UpperTheory_Cb_BimoduleProjections_fst_eq
import Theorems.hex_ab.hex_01.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_cancel
import Theorems.hex_90.hex_20.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_sch_iso
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution {q : ℕ} {i : ℤ} {Y B S S' : Scheme.{0}} (p : Y ⟶ B) (t : S ⟶ B) (a : S' ⟶ S)
    (h : Eqv _ (sch.map (pullback.fst (pullback.snd p t) a)) (tw q i)) : Eqv _ (sch.map (bm p t a)) (tw q i) := by
  rw [fst_eq, Functor.map_comp] at h
  exact LateralTheory.KummerTheory.AlgExtPf.eqv_cancel _ h (LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso _ _)
end UpperTheory.Cb.BimoduleProjections
