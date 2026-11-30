-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.nonempty_cechH_equiv_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:11:04.378555+00:00
-- url     : https://prove2.me/submissions/aebbdbb2-379a-48ab-9eee-76f1f11af2f6

import Mathlib
import Definitions.hex_e2.hex_15.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechLeray
import Definitions.hex_92.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_AffineVanishing
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Theorems.hex_11.hex_5d.Thm_GroundTheory_Arith_SchemeCoh_isCoverSystem_isBasicCover
import Theorems.hex_50.hex_5c.Thm_GroundTheory_Arith_SchemeCoh_goodAcyclic_modulesAb
import Theorems.hex_9c.hex_bd.Thm_GroundTheory_Arith_SchemeCoh_inter_eq_iInf
import Theorems.hex_cf.hex_5e.Thm_GroundTheory_Arith_SchemeCoh_nonempty_cechH_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe w w' u
variable {X : Scheme.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] {ι : Type w}
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a))) (n : ℕ) :
    Nonempty (cechH (modulesAb F).obj U n ≃+ Sheaf.H.{w'} (modulesAb F) n) :=
  nonempty_cechH_equiv isCoverSystem_isBasicCover U hU
    (fun i => by rw [inter_eq_iInf]; exact hUaff _ i) n (modulesAb F) (goodAcyclic_modulesAb F)
end GroundTheory.Arith.SchemeCoh
