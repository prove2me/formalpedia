-- Prove2me | solution 1 for LateralTheory.E.LeafNegPf.cone_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:56:30.158017+00:00
-- url     : https://prove2.me/submissions/4499068a-8c8e-461d-8058-268a33e2bb92

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
import Theorems.hex_48.hex_fa.Thm_LateralTheory_E_LeafNegPf_chains_isZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNegPf
namespace LateralTheory.E.LeafNegPf
theorem _root_.solution (R : Type) [CommRing R] {U E : Spc} (f : U ⟶ E) (p : ℤ) (hp : 0 < p) :
    IsZero ((mappingCone ((chains R).map f)).X p) := by
  rw [IsZero.iff_id_eq_zero]
  apply mappingCone.ext_from _ (p + 1) p rfl
  · exact (chains_isZero R U (p + 1) (by omega)).eq_of_src _ _
  · exact (chains_isZero R E p hp).eq_of_src _ _
end LateralTheory.E.LeafNegPf
