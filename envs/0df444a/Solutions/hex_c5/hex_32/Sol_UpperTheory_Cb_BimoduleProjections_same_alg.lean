-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.same_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:15:50.615948+00:00
-- url     : https://prove2.me/submissions/8ba9bd73-ce4f-421b-81b5-373f66d45a3c

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_e6.hex_ee.Thm_UpperTheory_Cb_BimoduleProjections_same_of
import Theorems.hex_5f.hex_2e.Thm_UpperTheory_Cb_BimoduleProjections_smooth_snd
import Theorems.hex_9c.hex_3e.Thm_LateralTheory_Fin_SHInv_etale_cohomology_algebraic_extension_invariance_of_places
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
theorem _root_.solution (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {B Y0 Y1 : Scheme.{0}} (p : Y0 ⟶ B) (g : Y1 ⟶ Y0)
    (V : B.Opens) (hp : SmP p V) (hg : SmP (g ≫ p) V) {L M : Type} [Field L] [IsAlgClosed L] [Field M] [IsAlgClosed M]
    (hq : IsUnit (q : L)) (x : Sp L ⟶ B) (hx : Set.range x ⊆ V) (f : L →+* M) :
    Same q i p g x (Spec.map (CommRingCat.ofHom f) ≫ x) := by
  have := hp.1
  have := hg.1
  have := smooth_snd p V hp.2 x hx
  have := smooth_snd (g ≫ p) V hg.2 x hx
  exact same_of p g x _ (LateralTheory.Fin.SHInv.etale_cohomology_algebraic_extension_invariance_of_places h2 h3 q L M f hq (pullback.snd p x) i)
    (LateralTheory.Fin.SHInv.etale_cohomology_algebraic_extension_invariance_of_places h2 h3 q L M f hq (pullback.snd (g ≫ p) x) i)
    (LateralTheory.Fin.SHInv.etale_cohomology_algebraic_extension_invariance_of_places h2 h3 q L M f hq (𝟙 _) i)
end UpperTheory.Cb.BimoduleProjections
