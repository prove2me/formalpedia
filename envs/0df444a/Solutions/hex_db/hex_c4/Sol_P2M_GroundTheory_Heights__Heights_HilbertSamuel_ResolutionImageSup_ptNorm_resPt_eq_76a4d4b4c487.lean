-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_ptNorm_resPt_eq_76a4d4b4c487
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:58:45.832873+00:00
-- url     : https://prove2.me/submissions/4e7cf060-60b4-44d0-8fad-19180a684831

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
import Theorems.hex_8b.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_ptNorm_smul_41178be12c99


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup
theorem _root_.solution (d : HSMDatum D Ω κ) {n : ℕ} {f : MvPolynomial (Ix κ) ℂ} (hf : f.IsHomogeneous n)
    {x y : d.R.X} (hy : y ∈ d.R.U x) :
    ptNorm d.m (RingHom.id ℂ) n f (resPt d y) = ptNorm d.m (RingHom.id ℂ) n f (d.R.lift x y) := by
  obtain ⟨c, hc, hcy⟩ := d.R.compat y x y ⟨d.R.mem_U y, hy⟩
  have h : resPt d y = c () • d.R.lift x y := by
    rw [resPt, hcy]
    rfl
  rw [h, ResolutionSupBound.ptNorm_smul d.m hf (hc ())]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup
