-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.fst_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:02:59.258136+00:00
-- url     : https://prove2.me/submissions/5786224e-696f-4ca0-8956-818c594386a7

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_ac.hex_9f.Thm_UpperTheory_Cb_BimoduleProjections_bm_fst
import Theorems.hex_2e.hex_ba.Thm_UpperTheory_Cb_BimoduleProjections_bm_snd
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution {Y B S S' : Scheme.{0}} (p : Y ⟶ B) (t : S ⟶ B) (a : S' ⟶ S) :
    pullback.fst (pullback.snd p t) a = (pullbackLeftPullbackSndIso p t a).hom ≫ bm p t a := by
  apply pullback.hom_ext
  · rw [Category.assoc, bm_fst, pullbackLeftPullbackSndIso_hom_fst]
  · rw [Category.assoc, bm_snd, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.condition]
end UpperTheory.Cb.BimoduleProjections
