-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.chains_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:14.111435+00:00
-- url     : https://prove2.me/submissions/bdbc07aa-d4ca-46a9-843c-467cfe39a610

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_16.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDblCokPf
import Theorems.hex_77.hex_c4.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_chainsXIso_nat
import Theorems.hex_78.hex_4c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_free_isPushout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution (R : Type) [CommRing R] (P : Arrow Spc) (p : ℕ) :
    IsPushout (((chains R).map P.hom).f (-(p : ℤ))) (((chains R).map P.hom).f (-(p : ℤ)))
      (((chains R).map (dbl.inl P)).f (-(p : ℤ))) (((chains R).map (dbl.inr P)).f (-(p : ℤ))) :=
  (free_isPushout R P p).of_iso' (chainsXIso R _ p) (chainsXIso R _ p) (chainsXIso R _ p)
    (chainsXIso R _ p) (chainsXIso_nat R _ p) (chainsXIso_nat R _ p)
    (chainsXIso_nat R _ p) (chainsXIso_nat R _ p)
end LateralTheory.CohomologicalPurity.Thom.ExcSp
