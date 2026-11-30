-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.shL_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:58:52.713451+00:00
-- url     : https://prove2.me/submissions/8d07d14e-7eff-4616-a22d-a4ef0513ea6b

import Definitions.hex_c0.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivA
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Theorems.hex_a4.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_measurable_shG
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (hF : BEFacts D) {h0 m : Mat k r} (hh0 : h0 ∈ UWset k r D.z)
    (hm : m ∈ Nset k r) : MeasurePreserving (shL h0 m) (D.μW.prod D.μN) (D.μW.prod D.μN) := by
  have hW : ∀ᵐ x ∂D.μW, (Matrix.of x : Mat k r) ∈ UWset k r D.z := ae_iff.mpr D.haarW.conc
  have hc : Continuous (rmulF (n := 2 * r + k + 1) h0) := by unfold rmulF; fun_prop
  have hf : MeasurePreserving (rmulF h0) D.μW D.μW := ⟨hc.measurable, D.haarW.right h0 hh0⟩
  haveI : IsFiniteMeasureOnCompacts D.μW := ⟨fun K hK => D.haarW.finite_compact K hK⟩
  haveI : SigmaFinite D.μW := by
    first
      | infer_instance
      | exact sigmaFinite_of_locallyFinite
  haveI : IsFiniteMeasureOnCompacts D.μN := ⟨fun K hK => D.haarN.finite_compact K hK⟩
  haveI : SigmaFinite D.μN := by
    first
      | infer_instance
      | exact sigmaFinite_of_locallyFinite
  unfold shL
  refine hf.skew_product (measurable_shG m) ?_
  filter_upwards [hW] with x hx
  obtain ⟨hc', -⟩ := hF.nrm _ hx m hm
  have e : shG m x = rmulF (Matrix.of x * m * (Matrix.of x)⁻¹) := rfl
  rw [e]
  exact D.haarN.right _ hc'
end ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
