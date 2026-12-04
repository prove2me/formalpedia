-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Conj.pow_sy_exchange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:42:05.302375+00:00
-- url     : https://prove2.me/submissions/d59d2029-2a91-4bf9-8516-dedc690cf7e4

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerZeroAt
import Definitions.hex_64.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowTwoSymplecticRelation
import Theorems.hex_5d.hex_d2.Thm_PositivityTheory_HtPt_Cc_pow_sy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (n : ℕ), pow2 B n * B.sy ^ n = ev (n := 2) ![pt R d 0, comp1 (B.A.act (n : O)) (pt R d 1)] B.sy * ev (n := 2) ![pt R d 1, pt R d 0] (pow1 B n) := by
  first
  | exact (fun R CommRing R d O CommRing O StarRing O B n => (PositivityTheory.HtPt.Cc.pow_sy R _ R d O _ O _ O B n))
  | (intros; exact (fun R CommRing R d O CommRing O StarRing O B n => (PositivityTheory.HtPt.Cc.pow_sy R _ R d O _ O _ O B n)))
  | (apply PositivityTheory.HtPt.Cc.pow_sy <;> first | assumption | infer_instance)
