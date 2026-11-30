-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_resEquiv_8da9cecd427e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:11:51.26876+00:00
-- url     : https://prove2.me/submissions/570ea731-b717-4b12-a836-e7eb449c0bb6

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
import Theorems.hex_9a.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_algEquiv_of_ker_eq_6d01c134d58d
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ea.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3
import Theorems.hex_bd.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_zero_iff_9d241324e3c6
import Theorems.hex_de.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_surjective_e2d3a3a53237
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {S : Type} [CommRing S] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
    (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime]
    (hloc : locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p) :
    ∃ φ : ResField S y c p ≃ₐ[S] ResField S y' c' p',
      ∀ u, φ (resMap y c p u) = resMap y' c' p' (RingEquiv.subringCongr hloc.symm u) := by
  let e := RingEquiv.subringCongr hloc.symm
  refine exists_algEquiv_of_ker_eq (resMap y c p) ((resMap y' c' p').comp e.toRingHom)
    (resMap_surjective y c p) ((resMap_surjective y' c' p').comp e.surjective) ?_ ?_
  · ext u
    rw [RingHom.mem_ker, RingHom.mem_ker]
    show resMap y c p u = 0 ↔ resMap y' c' p' (e u) = 0
    rw [resMap_eq_zero_iff, resMap_eq_zero_iff, isUnit_map_iff]
  · intro s
    have hs : algebraMap S Ω s ∈ locIn (chartRingOver S y c) p :=
      (mem_locIn_chart_iff y c p).mpr ⟨algebraMap S _ s, 1, Ideal.one_notMem p, by simp⟩
    exact ⟨⟨_, hs⟩, resMap_algebraMap y c p s hs, resMap_algebraMap y' c' p' s _⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
