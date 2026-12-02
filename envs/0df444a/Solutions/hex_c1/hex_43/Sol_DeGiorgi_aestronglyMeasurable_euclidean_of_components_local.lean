-- Prove2me | solution 1 for DeGiorgi.aestronglyMeasurable_euclidean_of_components_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:06.214162+00:00
-- url     : https://prove2.me/submissions/93507720-e626-4fa4-b720-30d91659538a

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {G : E → E}
    (hG_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume) :
    AEStronglyMeasurable G volume := by
  have h_ofLp : AEMeasurable (fun x => (WithLp.ofLp (G x) : Fin d → ℝ)) volume := by
    rw [aemeasurable_pi_iff]
    intro i
    simpa using (hG_comp i).aemeasurable
  have h_toLp_cont : Continuous (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by
    simpa using (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have h_toLp_meas : Measurable (fun x : Fin d → ℝ => WithLp.toLp 2 x) := h_toLp_cont.measurable
  have h_id : (fun x => WithLp.toLp 2 (WithLp.ofLp (G x))) = G := by
    funext x
    simp
  exact (h_toLp_meas.comp_aemeasurable h_ofLp).aestronglyMeasurable.congr <| EventuallyEq.of_eq h_id
end DeGiorgi
