-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensUnivPf.isZero_of_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:40.188165+00:00
-- url     : https://prove2.me/submissions/1706c490-0fc8-44ef-8522-53f032b85194

import Definitions.hex_8b.hex_83.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairUniversalProperty
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivPf
namespace LateralTheory.EtaleFoundations.TensUnivPf
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} (h : ∀ (U : Scheme.{0}) (x : Sec F U), x = 0) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext U x
  exact (h _ _).trans (h _ _).symm
end LateralTheory.EtaleFoundations.TensUnivPf
