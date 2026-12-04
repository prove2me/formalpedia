-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.rhoH_hom_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T04:10:04.758885+00:00
-- url     : https://prove2.me/submissions/8a7cce4d-68ef-4afc-b084-3d4826e663af

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Definitions.hex_d1.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairing
import Theorems.hex_3e.hex_7d.Thm_PositivityTheory_HtPt_Ca_rhoH_hom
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
theorem solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), (∃ ρH : O →+* Module.End R ((Fin d → R) × (Fin d → R)), ∀ a, ρH a = rhoH B a) ∧ (bil B.sy 1 1).transpose = - bil B.sy 1 1 ∧ ∀ a y y', pairH B (rhoH B a y) y' = pairH B y (rhoH B (star a) y') := by
  first | exact @PositivityTheory.HtPt.Ca.rhoH_hom | exact PositivityTheory.HtPt.Ca.rhoH_hom | (intros; apply PositivityTheory.HtPt.Ca.rhoH_hom <;> all_goals assumption)
