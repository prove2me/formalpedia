-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.germComp1_zero_of_noConstantCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:06:38.055926+00:00
-- url     : https://prove2.me/submissions/8f1070ff-daec-4031-9f53-a0a8b96f339a

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_HtPt_Ca_Z_zero
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
private theorem ev_sub_lemma_2 {σ : Type} (g : MvPowerSeries σ R) (hg : constantCoeff g = 0) :
    (1 : ℕ∞) ≤ g.order := by
  refine le_order fun e he => ?_
  have h0 : e.degree = 0 := by
    norm_cast at he
    omega
  rw [(Finsupp.degree_eq_zero_iff e).mp h0, coeff_zero_eq_constantCoeff_apply, hg]
end PositivityTheory.HtPt.Ca
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {n : ℕ} {φ : Pt R 1 d} (hφ : Z φ) : comp1 φ (0 : Pt R n d) = 0 := by
  funext i
  have hs := ev_sub_lemma (cechDeRhamTotalCocyclesOne (Z_zero (R := R) (n := n) (d := d)))
  have h1 : (1 : ℕ∞) ≤ (φ i).order := ev_sub_lemma_2 _ (hφ i)
  have h2 : (⊤ : ℕ∞) ≤ (ev ![(0 : Pt R n d)] (φ i)).order := by
    refine le_trans ?_ (le_order_subst hs (φ i))
    have ht : (⨅ p : Fin 1 × Fin d, (![(0 : Pt R n d)] p.1 p.2).order) = ⊤ := by
      simp
    rw [ht, ENat.top_mul (by intro h; rw [h] at h1; simp at h1)]
  exact order_eq_top_iff.mp (top_le_iff.mp h2)
end PositivityTheory.HtPt.Ca
