-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_num_mem_of_eq_748bc312907f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:44:46.586197+00:00
-- url     : https://prove2.me/submissions/005cbe75-6eb3-480f-ba51-30230ea51ea6

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {B : Subalgebra S Ω} {p : Ideal B} [hp : p.IsPrime] {a b a' b' : B} (hb : b ∉ p)
    (hb' : b' ∉ p) (h : (a : Ω) / b = a' / b') (ha : a ∈ p) : a' ∈ p := by
  have h0 := coe_ne_zero_of_not_mem hb
  have h0' := coe_ne_zero_of_not_mem hb'
  have e : a * b' = a' * b := by
    apply Subtype.ext
    push_cast
    rw [div_eq_div_iff h0 h0'] at h
    exact h
  have : a' * b ∈ p := e ▸ p.mul_mem_right b' ha
  exact (hp.mem_or_mem this).resolve_right hb
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
