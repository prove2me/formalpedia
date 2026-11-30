-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.gr_le_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:52:28.144156+00:00
-- url     : https://prove2.me/submissions/05c25419-7da4-41c1-9082-4ff864cf1884

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_55.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_self_mem_flagStep
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_flagStep_le_succ
import Theorems.hex_af.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_sub_mem
import Theorems.hex_b2.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_repr_eq_zero_of_mem
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
variable {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution (w β : Module.Basis (Fin r) Ω E) {L : Lat ξ E} {q : Cpt ξ}
    (hfr : L.IsFrameAt β q) (hst : ∀ j, flagStep Ω β j = flagStep Ω w j) (i : Fin r) {t : Ω}
    (ht : t ∈ L.gr w i q) : ∃ c ∈ regAt ξ q, t = c * w.repr (β i) i := by
  have hle : L.gr w i q ≤ Submodule.span (regAt ξ q) {w.repr (β i) i} := by
    refine Submodule.span_le.2 ?_
    rintro t ⟨e, he, hd⟩
    have he1 : e ∈ flagStep Ω β (i + 1) := by
      rw [hst]
      have := add_mem (flagStep_le_succ _ _ hd) (Submodule.smul_mem _ t (self_mem_flagStep (⇑w) i))
      simpa using this
    obtain ⟨c, hc⟩ := exists_sub_mem β i he1
    have hc1 := repr_eq_zero_of_mem β hc i le_rfl
    have hc2 : β.repr e i = c := by
      simpa [sub_eq_zero] using hc1
    have hcq : c ∈ regAt ξ q := by
      have h3 : ∑ j, β.repr e j • β j ∈ Submodule.span (regAt ξ q) (Set.range β) := by
        rw [β.sum_repr e, ← hfr.2]
        exact he
      rw [← hc2]
      exact coord_mem hfr.1 h3 i
    have h4 := repr_eq_zero_of_mem w hd i le_rfl
    rw [hst] at hc
    have h5 := repr_eq_zero_of_mem w hc i le_rfl
    simp only [map_sub, map_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, _root_.mul_one, sub_eq_zero] at h4 h5
    refine Submodule.mem_span_singleton.2 ⟨⟨c, hcq⟩, ?_⟩
    show c * w.repr (β i) i = t
    rw [← h5, h4]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle ht)
  exact ⟨c, c.2, hc.symm⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
