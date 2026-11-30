-- Prove2me | solution 1 for GlobalTheory.deg_lineHerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:56:13.9238+00:00
-- url     : https://prove2.me/submissions/138ab1a2-ac85-455c-96b6-d0f515107a5b

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_e8.hex_42.Thm_ReciprocityTheory_GeometryOfNumbersTheory_arakelovDegree_eq_degreeOfFamily
import Theorems.hex_c5.hex_e9.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ds_sum_log_normSq_embeddings
import Theorems.hex_95.hex_b4.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_absNorm_mul_relIndex_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory
theorem _root_.solution (n : (L →+* ℂ) → ℝ) (hn : ∀ s, 0 < n s) {𝔠 : FractionalIdeal (𝓞 L)⁰ L} (h𝔠 : 𝔠 ≠ 0) :
    deg (lineHerm n hn) (𝔠 : Submodule (𝓞 L) L) =
      -Real.log (FractionalIdeal.absNorm 𝔠) / finrank ℚ L - meanLog L n / 2 := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ 𝔠, a ≠ 0 := by
    simpa [FractionalIdeal.eq_zero_iff] using h𝔠
  have hf : IsFrame L (𝔠 : Submodule (𝓞 L) L) (fun _ : Fin 1 => a) :=
    ⟨fun _ => ha, linearIndependent_unique_iff.mpr ha0, fun x _ => by
      rw [Set.range_const, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨x / a, div_mul_cancel₀ x ha0⟩⟩
  let 𝔟 := FractionalIdeal.spanSingleton (𝓞 L)⁰ a⁻¹ * 𝔠
  have hm : ∀ x, x ∈ 𝔟 ↔ a * x ∈ 𝔠 := fun x => by
    rw [FractionalIdeal.mem_singleton_mul]
    exact ⟨fun ⟨y, hy, e⟩ => by rwa [e, mul_inv_cancel_left₀ ha0], fun h => ⟨_, h, by field_simp⟩⟩
  have h1 := ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.absNorm_mul_relIndex_one (𝔟 : Submodule (𝓞 L) L)
    (FractionalIdeal.fg_of_isNoetherianRing le_rfl 𝔟) (Submodule.one_le.2 ((hm 1).2 (by simpa using ha)))
  have e1 : (1 : Submodule (𝓞 L) L).toAddSubgroup.map (AddMonoidHom.mulLeft a) =
      (Submodule.span (𝓞 L) (Set.range fun _ : Fin 1 => a)).toAddSubgroup := by
    ext x
    simp [Submodule.mem_span_singleton, Algebra.smul_def, mul_comm]
  have e2 : (𝔟 : Submodule (𝓞 L) L).toAddSubgroup.map (AddMonoidHom.mulLeft a) =
      (𝔠 : Submodule (𝓞 L) L).toAddSubgroup := by
    ext x
    refine ⟨?_, fun h => ⟨a⁻¹ * x, (hm _).2 (by rwa [mul_inv_cancel_left₀ ha0]), mul_inv_cancel_left₀ ha0 x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hm y).1 hy
  rw [← AddSubgroup.relIndex_map_map_of_injective (f := AddMonoidHom.mulLeft a) _ _ (mul_right_injective₀ ha0),
    e1, e2] at h1
  change FractionalIdeal.absNorm 𝔟 * _ = 1 at h1
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, Algebra.norm_inv, abs_inv] at h1
  have hN : Algebra.norm ℚ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha0
  have hc : FractionalIdeal.absNorm 𝔠 ≠ 0 := (map_ne_zero _).2 h𝔠
  have h2 := (eq_inv_of_mul_eq_one_right h1)
  have h3 := congrArg (fun q : ℚ => Real.log (q : ℝ)) h2
  simp only [Rat.cast_natCast, mul_inv, inv_inv, Rat.cast_mul, Rat.cast_inv, Rat.cast_abs] at h3
  rw [Real.log_mul (by simpa using hN) (by simpa using hc), Real.log_inv] at h3
  have h4 : ∀ s, Real.log ((lineHerm n hn).gram s fun _ : Fin 1 => a).det.re =
      Real.log (n s) + Real.log (Complex.normSq (s a)) := fun s => by
    rw [← Real.log_mul (hn s).ne' (by simpa using ha0), Matrix.det_fin_one]
    congr 1
    simp [HermFam.gram, lineHerm, Complex.normSq_apply]
  rw [arakelovDegree_eq_degreeOfFamily _ (FractionalIdeal.fg_of_isNoetherianRing le_rfl 𝔠) hf, degreeOfFamily, h3, meanLog]
  simp only [h4, Finset.sum_add_distrib, ds_sum_log_normSq_embeddings a ha0]
  ring
end GlobalTheory
