-- Prove2me | solution 1 for GlobalTheory.GermJets.exists_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:47.973651+00:00
-- url     : https://prove2.me/submissions/153ef299-240e-4d82-afb4-44aa6b0135b7

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Theorems.hex_24.hex_83.Thm_GlobalTheory_JetSer_toJetHom_apply
import Theorems.hex_13.hex_6e.Thm_GlobalTheory_JetSer_toJet_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermJets
namespace GlobalTheory.GermJets
theorem _root_.solution {V F κ : Type} [CommRing V] [Field F] [Finite κ] (φ : V →+* F) (v : AddValuation F (WithTop ℚ))
    (hφ : ∀ x, 0 ≤ v (φ x)) (n : ℕ) {l : ℕ} (gi : Fin l → MvPowerSeries κ V)
    (hs : Submodule.span V (Set.range fun i => JetSer.toJet n (gi i)) = ⊤) (g : MvPowerSeries κ F)
    (hg : ∀ mo, 0 ≤ v (MvPowerSeries.coeff mo g)) :
    ∃ c : Fin l → F, (∀ i, 0 ≤ v (c i)) ∧
      (∀ mo, 0 ≤ v (MvPowerSeries.coeff mo (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map φ (gi i)))) ∧
      ∀ mo : κ →₀ ℕ, mo.degree ≤ n →
        MvPowerSeries.coeff mo (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map φ (gi i)) = MvPowerSeries.coeff mo g := by
  classical
  have h : ∀ m : κ →₀ ℕ, ∃ b : Fin l → V, ∀ e : κ →₀ ℕ, e.degree ≤ n →
      ∑ i, b i * MvPowerSeries.coeff e (gi i) = if e = m then 1 else 0 := by
    intro m
    have hm : JetSer.toJet n (MvPowerSeries.monomial m (1 : V)) ∈
        Submodule.span V (Set.range fun i => JetSer.toJet n (gi i)) := by rw [hs]; trivial
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun V).1 hm
    refine ⟨b, fun e he => ?_⟩
    have h2 : JetSer.toJet n (∑ i, b i • gi i) = JetSer.toJet n (MvPowerSeries.monomial m (1 : V)) := by
      rw [← hb, ← JetSer.toJetHom_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, JetSer.toJetHom_apply]
    have h3 := (JetSer.toJet_eq_iff n _ _).1 h2 e (by omega)
    rw [MvPowerSeries.coeff_monomial, map_sum] at h3
    simpa using h3
  choose b hb using h
  let S := (Finsupp.finite_of_degree_le (σ := κ) n).toFinset
  have hc : ∀ i, 0 ≤ v (∑ m ∈ S, MvPowerSeries.coeff m g * φ (b m i)) := fun i =>
    AddValuation.map_le_sum v fun m _ => by rw [AddValuation.map_mul]; exact add_nonneg (hg m) (hφ _)
  refine ⟨fun i => ∑ m ∈ S, MvPowerSeries.coeff m g * φ (b m i), hc, fun mo => ?_, fun mo hmo => ?_⟩
  · rw [map_sum]
    refine AddValuation.map_le_sum v fun i _ => ?_
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, AddValuation.map_mul]
    exact add_nonneg (hc i) (hφ _)
  · rw [map_sum]
    simp only [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ m ∈ S, ∑ i, MvPowerSeries.coeff m g * φ (b m i) * φ (MvPowerSeries.coeff mo (gi i)) =
        if mo = m then MvPowerSeries.coeff m g else 0 := by
      intro m _
      simp only [_root_.mul_assoc, ← map_mul]
      rw [← Finset.mul_sum, ← map_sum, hb m mo hmo]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos]
    simpa [S] using hmo
end GlobalTheory.GermJets
