-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_coeffs_zero_8259b1a79103
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:15:10.908783+00:00
-- url     : https://prove2.me/submissions/b0bf5a64-87f1-420a-8b8c-0420adc26a25

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
theorem _root_.solution {n : ℕ} (φ : KosC S ι V R 0 n) (I : KH.Cell K ι n)
    (w : Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) : contr w (coeffs φ I) = fun _ => 0 := by
  funext J
  unfold contr coeffs
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj hc
  · rfl
  · exact absurd hc (Finset.card_ne_zero.mpr (Finset.insert_nonempty j J))
  · exact (congrArg (fun x => (kosSign J j : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) * x)
        (mul_zero _)).trans (mul_zero _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
