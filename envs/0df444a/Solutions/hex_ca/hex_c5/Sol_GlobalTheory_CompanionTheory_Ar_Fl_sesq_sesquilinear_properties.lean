-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.sesq_sesquilinear_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:10:27.245849+00:00
-- url     : https://prove2.me/submissions/266d6b5a-03d8-4677-8a86-be50787e76f9

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Theorems.hex_85.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_eq_of_trace_pairing_eq
import Theorems.hex_70.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Fl_trace_mul_sesq_eq_form
import Theorems.hex_ad.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Fl_Datum_EF_antisymm
import Theorems.hex_eb.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Fl_Host_bar_bar
import Theorems.hex_e3.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Fl_trace_complexConj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution (D : Datum H) :
    (∀ (a : 𝓞 E) x y, Algebra.trace ℚ E ((a : E) * sesq D x y) = (D.EF (a • x) y : ℚ)) ∧
      (∀ x x' y, sesq D (x + x') y = sesq D x y + sesq D x' y) ∧
      (∀ x y y', sesq D x (y + y') = sesq D x y + sesq D x y') ∧
      (∀ (a : 𝓞 E) x y, sesq D (a • x) y = a * sesq D x y) ∧
      (∀ (a : 𝓞 E) x y, sesq D x (a • y) = IsCMField.complexConj E (a : E) * sesq D x y) ∧
      (∀ x y, sesq D y x = -IsCMField.complexConj E (sesq D x y)) ∧
      ∀ δ ∈ differentIdeal ℤ (𝓞 E), ∀ x y, ∃ b : 𝓞 E, (δ : E) * sesq D x y = b := by
  refine ⟨trace_mul_sesq_eq_form D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' y
    simp only [sesq, smul_add, map_add, LinearMap.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  · intro x y y'
    simp only [sesq, map_add, Int.cast_add, add_mul, Finset.sum_add_distrib]
  · intro a x y
    apply eq_of_trace_pairing_eq
    intro c
    rw [trace_mul_sesq_eq_form, ← _root_.mul_assoc, ← map_mul, trace_mul_sesq_eq_form, smul_smul]
  · intro a x y
    apply eq_of_trace_pairing_eq
    intro c
    have h1 : D.EF (c • x) (a • y) = D.EF ((H.bar a * c) • x) y := by
      conv_lhs => rw [← Host_bar_bar (H := H) a]
      rw [← D.adj, smul_smul]
    rw [trace_mul_sesq_eq_form, h1, ← _root_.mul_assoc, mul_comm (c : E), ← H.bar_eq, ← map_mul, trace_mul_sesq_eq_form]
  · intro x y
    apply eq_of_trace_pairing_eq
    intro c
    have h1 : D.EF (c • y) x = -D.EF ((H.bar c) • x) y := by
      rw [Datum_EF_antisymm, D.adj, Host_bar_bar]
    rw [trace_mul_sesq_eq_form, h1, mul_neg, map_neg, Int.cast_neg, neg_inj]
    have h2 : (c : E) * IsCMField.complexConj E (sesq D x y) =
        IsCMField.complexConj E (((H.bar c : 𝓞 E) : E) * sesq D x y) := by
      rw [map_mul, H.bar_eq, IsCMField.complexConj_apply_apply]
    rw [h2, trace_complexConj, trace_mul_sesq_eq_form]
  · intro δ hδ x y
    have hdual : sesq D x y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
      rw [FractionalIdeal.mem_dual (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 E)) E) _ _ _)]
      intro c hc
      obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hc
      refine ⟨D.EF (c • x) y, ?_⟩
      rw [Algebra.traceForm_apply, mul_comm, ← RingOfIntegers.coe_eq_algebraMap, trace_mul_sesq_eq_form]
      simp
    have hmul : (δ : E) * sesq D x y ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) *
        FractionalIdeal.dual ℤ ℚ 1) :=
      FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨δ, hδ, rfl⟩) hdual
    rw [coeIdeal_differentIdeal ℤ ℚ, inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 E)) E) _ _ _))] at hmul
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 hmul
    exact ⟨b, hb.symm⟩
end GlobalTheory.CompanionTheory.Ar.Fl
