-- Prove2me | solution 1 for PositivityTheory.Xgp.lemma_v.geoNum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:15:37.744423+00:00
-- url     : https://prove2.me/submissions/95dff772-d187-40dd-b519-c6d611507dfc

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_6e.hex_39.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_X_lemma_v
import Theorems.hex_a3.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_Known_divSuppArith
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_47.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_charOf_eq_of_mem
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.lemma_v
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.lemma_v
theorem _root_.solution (hK : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.KleimanNefIntersectionNonneg) {P : Ideal (MRing ι)} {D : ℕ}
    (hP : IsArithVar P (D + 1)) {p : ℕ} (hp : p.Prime) {a : Fin D → K → ℤ} (ha : ∀ j, NefAt P p (a j))
    {W : Ideal (MRing ι)} (hW : W ∈ divSupp P (C (p : ℤ))) : 0 ≤ geoNum D W a := by
  have hle : P ⊔ Ideal.span {(C (p : ℤ) : MRing ι)} ≤ W := hW.1.1.2
  have hpW : (p : MRing ι) ∈ W := by
    have := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    rwa [map_natCast] at this
  have hnot : ∀ V : Ideal (MRing ι), IsHorizontal V → (C (p : ℤ) : MRing ι) ∉ V := by
    intro V hV h
    have h1 : (p : ℤ) ∈ V.comap (C : ℤ →+* MRing ι) := h
    rw [hV, Ideal.mem_bot] at h1
    exact hp.ne_zero (by exact_mod_cast h1)
  have hsec : IsSectionOn P (oneLine (ι := ι)) (C (p : ℤ)) := by
    refine ⟨0, fun k => rfl, fun m hm k => ?_, hnot P hP.2.2.1⟩
    classical
    have hm0 : m = 0 := by
      by_contra h
      exact (mem_support_iff.1 hm) (by rw [coeff_C, if_neg (Ne.symm h)])
    simp [hm0]
  have hnh : ¬ IsHorizontal W := fun h => hnot W h (by rwa [map_natCast])
  obtain ⟨h1, h2, h3⟩ := (ReciprocityTheory.ChartRestriction.G.Geo.divSuppArith K ι P D _ _ W hP hsec hW).2 hnh
  refine hK K ι W D a h1 h2.ne_zero h3 fun j W' hW' hWW' hdim => ?_
  exact ha j W' hW' (le_sup_left.trans (hle.trans hWW'))
    (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.charOf_eq_of_mem hW'.1 hp (hWW' hpW)) hdim
end PositivityTheory.Xgp.lemma_v
