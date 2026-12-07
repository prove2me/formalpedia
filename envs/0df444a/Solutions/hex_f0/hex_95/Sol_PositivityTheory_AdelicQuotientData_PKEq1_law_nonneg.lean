-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKEq1.law_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:12.611322+00:00
-- url     : https://prove2.me/submissions/b48a5e07-7a5f-464b-b7f3-f66b28ba3b72

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_44.hex_64.Thm_GroundTheory_Automorphic_Iwasawa_eq_zero_of_valuation_zpow_uniformizer_eq_one
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
variable {w : Pl E}
namespace PositivityTheory.AdelicQuotientData.PKEq1
theorem _root_.solution (hk : 1 ≤ k) {κ : GL (Fin k) (w.adicCompletion E)} (hκ : κ ∈ GLnLocal.integralGL _ k)
    {m : ℤ} (h : ∀ c : Fin k, (GLnLocal.uniformizer (w.adicCompletion E) : w.adicCompletion E) ^ m *
      κ.val ⟨k - 1, by omega⟩ c ∈ 𝒪[w.adicCompletion E]) : 0 ≤ m := by
  set π := (GLnLocal.uniformizer (w.adicCompletion E) : w.adicCompletion E)
  set ℓ : Fin k := ⟨k - 1, by omega⟩
  have hsum : π ^ m = ∑ c, (π ^ m * κ.val ℓ c) * (κ⁻¹ : GL (Fin k) _).val c ℓ := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have : ∑ c, κ.val ℓ c * (κ⁻¹ : GL (Fin k) _).val c ℓ = 1 := by
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [this, mul_one]
  have h1 : π ^ m ∈ 𝒪[w.adicCompletion E] := by
    rw [hsum]
    exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (h c) (((GLnLocal.mem_integralGL_iff _ _).1 hκ).2 _ _)
  by_contra hneg
  have h2 : π ^ (-m) ∈ 𝒪[w.adicCompletion E] := by
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    rw [hj, zpow_natCast]
    exact Subring.pow_mem _ (GLnLocal.uniformizer _).2 j
  have hπ : π ≠ 0 := fun h0 => (GLnLocal.irreducible_uniformizer (w.adicCompletion E)).ne_zero (Subtype.ext h0)
  have hprod : π ^ m * π ^ (-m) = 1 := by rw [← zpow_add₀ hπ, add_neg_cancel, zpow_zero]
  have v1 := (Valuation.mem_integer_iff _ _).1 h1
  have v2 := (Valuation.mem_integer_iff _ _).1 h2
  have hv : ValuativeRel.valuation (w.adicCompletion E) (π ^ m) = 1 := by
    refine le_antisymm v1 (not_lt.1 fun hlt => ?_)
    have := congrArg (ValuativeRel.valuation (w.adicCompletion E)) hprod
    rw [map_mul, map_one] at this
    have h3 : ValuativeRel.valuation (w.adicCompletion E) (π ^ m) * ValuativeRel.valuation (w.adicCompletion E) (π ^ (-m)) ≤
        ValuativeRel.valuation (w.adicCompletion E) (π ^ m) := by
      calc _ ≤ ValuativeRel.valuation (w.adicCompletion E) (π ^ m) * 1 := by gcongr
        _ = _ := mul_one _
    rw [this] at h3
    exact absurd (lt_of_le_of_lt h3 hlt) (lt_irrefl _)
  exact hneg (le_of_eq (Iwasawa.eq_zero_of_valuation_zpow_uniformizer_eq_one _ hv).symm)
end PositivityTheory.AdelicQuotientData.PKEq1
