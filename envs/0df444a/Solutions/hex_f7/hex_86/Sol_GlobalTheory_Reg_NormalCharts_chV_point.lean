-- Prove2me | solution 1 for GlobalTheory.Reg.NormalCharts.chV_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:55:45.732701+00:00
-- url     : https://prove2.me/submissions/4f79319a-9b1d-4b68-8fbb-2e395e334164

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_c5.hex_1a.Thm_GlobalTheory_Reg_NormalCharts_chV_of
import Theorems.hex_1b.hex_6c.Thm_GlobalTheory_Reg_NormalCharts_mem_R_of_mem_B
import Theorems.hex_58.hex_c7.Thm_GlobalTheory_Reg_NormalCharts_mem_range_of_mem_B
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_Reg_openChart_regular_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.NormalCharts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} (P : PChart Xo c β)
  {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [IsDomain A]
  [Algebra O A] (io : c.F →+* FractionRing O) (α : P.Ω →+* FractionRing A)
variable (hβ : ∀ a, io (β a) ∈ Set.range (algebraMap O (FractionRing O)))
  (hK : ∀ (k : c.F) (a b : O), io k * algebraMap O _ b = algebraMap O _ a →
    α (algebraMap c.F P.Ω k) * algebraMap A _ (algebraMap O A b) = algebraMap A _ (algebraMap O A a))
  (hg : ∀ g ∈ P.gens, α g ∈ Set.range (algebraMap A (FractionRing A)))
include hβ hK hg
namespace GlobalTheory.Reg.NormalCharts
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (φ : A →+* V)
    (e : P.Ω) (he : e ∈ P.es) (ψ : P.R e →+* FractionRing V)
    (hψ : ∀ (r : P.R e) (x s : A), α r * algebraMap A _ s = algebraMap A _ x →
      ψ r * algebraMap V _ (φ s) = algebraMap V _ (φ x))
    (hφ : ∀ a : O, a ≠ 0 → φ (algebraMap O A a) ≠ 0) :
    (∃ x ∈ bdry P α, φ x ≠ 0) ∧ ∀ (n : ℕ) (r : P.R e), ChV φ n (α r) (nval V n (ψ r)) := by
  obtain ⟨eb, heb⟩ := mem_range_of_mem_B P io α hβ hK hg (P.es_mem e he).2
  have h0 : φ eb ≠ 0 := by
    intro h
    let r : P.R e := ⟨e, mem_R_of_mem_B P e (P.es_mem e he).2⟩
    let r' : P.R e := ⟨e⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    have h1 := hψ r eb 1 (by rw [map_one, mul_one, heb])
    rw [h, map_one, map_one, mul_one, map_zero] at h1
    have h2 : r * r' = 1 := Subtype.ext (mul_inv_cancel₀ (P.es_mem e he).1)
    have h3 := congrArg ψ h2
    rw [map_mul, h1, zero_mul, map_one] at h3
    exact zero_ne_one h3
  refine ⟨⟨eb, Ideal.subset_span ⟨e, he, heb⟩, h0⟩, fun n r => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨x, t, hx⟩ := (GlobalTheory.Reg.openChart_regular_away c.F P.Ω O A io P.gens e α eb ϖ hϖ (P.es_mem e he).1 heb hK
    hg).1 r r.2
  refine chV_of φ n _ _ x _ ?_ hx (hψ r x _ hx)
  rw [map_pow, map_mul]
  exact pow_ne_zero _ (mul_ne_zero (hφ ϖ hϖ.ne_zero) h0)
end GlobalTheory.Reg.NormalCharts
