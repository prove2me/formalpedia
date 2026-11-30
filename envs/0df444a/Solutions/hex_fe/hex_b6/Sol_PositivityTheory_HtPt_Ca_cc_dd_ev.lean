-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.cc_dd_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:20.21054+00:00
-- url     : https://prove2.me/submissions/beadc1db-3cb6-408a-b045-a7159d8348fb

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_85.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_ev
import Theorems.hex_ed.hex_ba.Thm_PositivityTheory_HtPt_Ca_cc_d_ev
import Theorems.hex_69.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_pderiv_ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) (s t : Fin n × Fin d) (f : PS R m d)
    (hf : ∀ p, constantCoeff (pderiv R p f) = 0) :
    constantCoeff (pderiv R s (pderiv R t (ev a f))) =
      ∑ p : Fin m × Fin d, (∑ q : Fin m × Fin d, constantCoeff (pderiv R q (pderiv R p f)) *
        constantCoeff (pderiv R s (a q.1 q.2))) * constantCoeff (pderiv R t (a p.1 p.2)) := by
  rw [ReciprocityTheory.ChartRestriction.G.TB.ChartChgPfTP.pderiv_ev a ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, cc_ev ha, hf, zero_mul, zero_add,
    cc_d_ev ha, mul_comm]
end PositivityTheory.HtPt.Ca
