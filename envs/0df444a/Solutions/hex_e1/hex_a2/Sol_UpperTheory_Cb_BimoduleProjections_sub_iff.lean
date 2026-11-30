-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.sub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:12.258368+00:00
-- url     : https://prove2.me/submissions/b0c57756-1078-4c66-aa66-0fa3d89d57b2

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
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
theorem _root_.solution (q : ℕ) (i m : ℤ) {P P' : Scheme.{0}} (f : P' ⟶ P) (b : Function.Bijective (pl q i f m)) :
    Subsingleton (Ht q (sch.obj P) m i) ↔ Subsingleton (Ht q (sch.obj P') m i) :=
  (Equiv.ofBijective _ b).subsingleton_congr
end UpperTheory.Cb.BimoduleProjections
