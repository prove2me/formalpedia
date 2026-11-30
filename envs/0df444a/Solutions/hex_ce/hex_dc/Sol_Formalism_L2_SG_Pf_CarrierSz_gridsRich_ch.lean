-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.gridsRich_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:15:52.388111+00:00
-- url     : https://prove2.me/submissions/6933321b-8958-4b80-add0-4fefe96c7c1d

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
import Theorems.hex_f9.hex_00.Thm_Formalism_L2_SG_Pf_CarrierSz_richAt_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hlen : 6 * (S.Ntop : ℝ) ^ 3 + 6 * S.Ntop ≤ S.G.Del / 2 - 5 / 2)
    (hg : ∀ v, S.grid v = gridCh (S.G.place (S.pl v)) S.l S.Ntop (2 * S.G.r))
    (hg1 : ∀ v, S.grid1 v = grid1Of (S.G.place (S.pl v)) S.l S.Ntop) :
    ∀ v, S.Ntop ≤ (S.grid1 v).card ∧ ∀ a, 1 ≤ a → a ≤ S.Ntop → ∀ n ≤ 2 * S.G.r,
      ∃ y : Fin (n + 1) → ℝ, Function.Injective y ∧ (∀ j, y j ∈ S.grid v a) ∧
        ∑ j, |Formalism.FourierDecayAlt.F7.lagCo y j| ≤ (28 * S.Ntop / (S.cutHi v - S.cutLo v)) ^ n := by
  intro v
  rw [hg, hg1]
  have hN : 3 ≤ S.Ntop := by unfold C.HidaSetting.Ntop C.Kst; omega
  exact richAt_ch _ _ _ _ hN hlen
end Formalism.L2.SG.Pf.CarrierSz
