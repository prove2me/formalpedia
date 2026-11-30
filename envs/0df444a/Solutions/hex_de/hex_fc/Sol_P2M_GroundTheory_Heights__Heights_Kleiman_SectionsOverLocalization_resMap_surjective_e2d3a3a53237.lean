-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_surjective_e2d3a3a53237
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:46.816906+00:00
-- url     : https://prove2.me/submissions/8c264bd7-a5b8-49f1-ad53-2f8f32f4ab0a

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Theorems.hex_f8.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_48eecaa66085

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
noncomputable section
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
  (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [hp : p.IsPrime]
open IndefiniteRowSideFullHecke.Kleiman2 (ResField residue resImage)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution : Function.Surjective (resMap y c p) := by
  intro z
  obtain ⟨x0, y0, hy0, rfl⟩ := IsFractionRing.div_surjective (A := chartRingOver S y c ⧸ p) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x0
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y0
  have hb : b ∉ p := by
    intro h
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h
    rw [h] at hy0
    have : Nontrivial (chartRingOver S y c ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    exact zero_notMem_nonZeroDivisors hy0
  refine ⟨⟨(a : Ω) / b, (mem_locIn_chart_iff y c p).mpr ⟨a, b, hb, rfl⟩⟩, ?_⟩
  rw [resMap_eq y c p _ hb rfl]
  rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
