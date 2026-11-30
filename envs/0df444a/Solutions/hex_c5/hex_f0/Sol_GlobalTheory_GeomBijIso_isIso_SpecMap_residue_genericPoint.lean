-- Prove2me | solution 1 for GlobalTheory.GeomBijIso.isIso_SpecMap_residue_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:34.781801+00:00
-- url     : https://prove2.me/submissions/30f1fed3-2fe4-40fe-a7e6-5f0a4733c09e

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso
namespace GlobalTheory.GeomBijIso
theorem _root_.solution (T : Scheme.{0}) [IsIntegral T] :
    IsIso (Spec.map (T.residue (genericPoint T))) := by
  rw [isIso_SpecMap_iff]
  refine ⟨?_, IsLocalRing.residue_surjective⟩
  letI : Field (T.presheaf.stalk (genericPoint T)) := inferInstanceAs (Field T.functionField)
  exact RingHom.injective _
end GlobalTheory.GeomBijIso
