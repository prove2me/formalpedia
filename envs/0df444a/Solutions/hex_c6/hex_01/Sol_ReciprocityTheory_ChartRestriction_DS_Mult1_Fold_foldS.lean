-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.foldS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:47.262126+00:00
-- url     : https://prove2.me/submissions/6e388f5a-ea02-416d-909e-064a96e5e5a7

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Theorems.hex_fc.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_Fm
import Theorems.hex_5f.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_Gm
import Theorems.hex_e6.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_bet
import Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_bet_nonneg
import Theorems.hex_d0.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_integrable_bet
import Theorems.hex_f8.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_orbN_pos
import Theorems.hex_ca.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_orbN_inv
import Theorems.hex_ab.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_orbN
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_74.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_S
import Theorems.hex_0b.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_of_haarOn
import Theorems.hex_f5.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv
import Theorems.hex_3e.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul
import Theorems.hex_82.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul_inv
import Theorems.hex_4e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_sigmaFinite_of_haarOn
import Theorems.hex_b2.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_cutFold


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
theorem _root_.solution (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) :
    ∃ b : Mt k r → ℝ, Measurable b ∧ (∀ x, 0 ≤ b x) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : Mt k r → E),
        Integrable φ D.μG →
        Integrable (fun p : (Mt k r × Mt k r) × Mt k r => b p.2 • φ (Fm p.1 p.2)) ((D.μW.prod D.μN).prod D.μG) ∧
          ∫ x, φ x ∂D.μG = ∫ x, b x • ∫ p, φ (Fm p x) ∂(D.μW.prod D.μN) ∂D.μG := by
  have sW := sigmaFinite_of_haarOn D.haarW
  have sN := sigmaFinite_of_haarOn D.haarN
  have sG := sigmaFinite_of_haarOn D.haarG
  have hb0 : ∀ x, 0 ≤ bet x / orbN D x := fun x =>
    div_nonneg (bet_nonneg x) (integral_nonneg fun p => bet_nonneg _)
  refine ⟨fun x => bet x / orbN D x, measurable_bet.div (measurable_orbN D), hb0, ?_⟩
  intro E _ _ _ φ hφ
  refine cutFold D.μG (D.μW.prod D.μN) Fm Gm measurable_Fm measurable_Gm ?_ ?_ (fun x => bet x / orbN D x)
    (measurable_bet.div (measurable_orbN D)) hb0 ?_ φ hφ
  · filter_upwards [ae_mem_S D] with p hp
    exact D.haarG.left _ (gv_inv (gv_mul hp.2.1 hp.1.1))
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := D.μW.prod D.μN) (ν := D.μG)).ae (ae_mem_S D)]
      with q hq
    have hs : sP q.1 ∈ GV k r := gv_mul hq.2.1 hq.1.1
    show (sP q.1 * ((sP q.1)⁻¹ * Matrix.of q.2) : Mat k r) = Matrix.of q.2
    rw [← Matrix.mul_assoc, gv_mul_inv hs, Matrix.one_mul]
  · filter_upwards [ae_mem_of_haarOn D.haarG] with x hx
    have hae : (fun p => bet (Gm p x) / orbN D x) =ᵐ[D.μW.prod D.μN] fun p => bet (Gm p x) / orbN D (Gm p x) := by
      filter_upwards [ae_mem_S D] with p hp
      rw [orbN_inv h D hp x]
    refine ⟨((integrable_bet h D hD hx).div_const _).congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_div]
    exact div_self (orbN_pos h D hD hx).ne'
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
