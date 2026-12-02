-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.beta_rhoH_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:37.190907+00:00
-- url     : https://prove2.me/submissions/1be132ee-696b-4142-86fb-6e5eed97eb4b

import Theorems.hex_26.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Conj_dotProduct_beta
import Theorems.hex_4e.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Conj_AlphaAct_alpha_comm_act
import Theorems.hex_dd.hex_fa.Thm_PositivityTheory_HtPt_Ca_pairH_adj
import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_1a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaEquivariantFrobeniusStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_9b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BetaEquivariantFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv
theorem solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O]
    [StarRing O] (B : FB R d O) (a : O) (y : (Fin d → R) × (Fin d → R)),
    beta B p (rhoH B a y) = ((rho B (star a)).transpose.map (· ^ p)).mulVec (beta B p y) := by
  intro R _ p _ _ d O _ _ B a y
  have h : ∀ u : Fin d → R,
      u ⬝ᵥ beta B p (rhoH B a y) =
        u ⬝ᵥ ((rho B (star a)).transpose.map (· ^ p)).mulVec (beta B p y) := by
    intro u
    calc
      u ⬝ᵥ beta B p (rhoH B a y) = pairH B (alpha B p u) (rhoH B a y) :=
        dotProduct_beta B p u (rhoH B a y)
      _ = pairH B (rhoH B (star a) (alpha B p u)) y := by
        simpa only [star_star] using
          (PositivityTheory.HtPt.Ca.pairH_adj B (star a) (alpha B p u) y).symm
      _ = pairH B (alpha B p (((rho B (star a)).map (· ^ p)).mulVec u)) y := by
        rw [← GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct.alpha_comm_act R p d O B (star a) u]
      _ = (((rho B (star a)).map (· ^ p)).mulVec u) ⬝ᵥ beta B p y :=
        (dotProduct_beta B p _ y).symm
      _ = u ⬝ᵥ ((rho B (star a)).transpose.map (· ^ p)).mulVec (beta B p y) := by
        rw [Matrix.transpose_map, Matrix.dotProduct_transpose_mulVec]
        exact dotProduct_comm _ _
  funext i
  simpa only [single_one_dotProduct] using h (Pi.single i 1)

