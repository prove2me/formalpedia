-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.ev_ev_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:36:16.032158+00:00
-- url     : https://prove2.me/submissions/3174f8b1-45f7-4c9d-84eb-ec17bd190cd7

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
import Theorems.hex_9a.hex_10.Thm_PositivityTheory_HtPt_Cb_ep_ptPow
import Theorems.hex_81.hex_e5.Thm_PositivityTheory_HtPt_Cb_frob_subst
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ}
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {φ : Pt R 1 d} (hφ : Z φ) (f : PS R 1 d) :
    ev ![φ] (ev (n := 1) ![ptPow R d p 0] f) =
      ev (n := 1) ![ptPow R d p 0] (ev ![fun i => MvPowerSeries.map (frobenius R p) (φ i)] f) := by
  have hψ : Z (fun i => MvPowerSeries.map (frobenius R p) (φ i)) := by
    intro i
    simp [hφ i]
  have hφ' : ZZ ![φ] := ZZ_cons hφ ZZ_nil
  have hq : ZZ (n := 1) ![ptPow R d p 0] := ZZ_cons (Z_ptPow p 0) ZZ_nil
  rw [ev1 hφ' (Z_ptPow p 0), ev1 hq hψ, ep_ptPow p hφ']
  congr 1
  funext k i
  simp only [ep, Matrix.cons_val_fin_one]
  rw [frob_subst R p d 1 (φ i)]
  congr 1
  funext k'
  rw [Fin.fin_one_eq_zero k']
  rfl
end PositivityTheory.HtPt.Cb
