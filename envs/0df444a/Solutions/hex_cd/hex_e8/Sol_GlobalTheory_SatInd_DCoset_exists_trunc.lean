-- Prove2me | solution 1 for GlobalTheory.SatInd.DCoset.exists_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:50.328563+00:00
-- url     : https://prove2.me/submissions/061ec25d-26e0-4e4d-a949-3dd51c8b16b9

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
import Theorems.hex_80.hex_fe.Thm_GlobalTheory_SatInd_DCoset_le_ofAdd_neg_one_of_lt_one
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SatInd.DCoset
theorem _root_.solution (ϖ : K)
    (hϖ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ϖ =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {R : Set K} (hRf : R.Finite) (hRO : R ⊆ intL K)
    (hR : ∀ x ∈ intL K, ∃ r ∈ R, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (x - r) < 1) :
    ∀ N : ℕ, ∃ T : Set K, T.Finite ∧ T ⊆ intL K ∧ ∀ x ∈ intL K, ∃ t ∈ T,
      (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (x - t) ≤
        (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ϖ ^ N := by
  set v := (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
  have h0 : v ϖ ≠ 0 := by rw [hϖ]; exact WithZero.coe_ne_zero
  have hϖ0 : ϖ ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hϖ1 : v ϖ ≤ 1 := by
    rw [hϖ, ← WithZero.coe_one, WithZero.coe_le_coe]
    show (-1 : ℤ) ≤ 0
    norm_num
  have hϖO : ϖ ∈ intL K := (Valuation.mem_integer_iff _ _).2 hϖ1
  intro N
  induction N with
  | zero =>
    refine ⟨{0}, Set.finite_singleton 0, ?_, ?_⟩
    · rintro _ rfl; exact (intL K).zero_mem
    · intro x hx
      refine ⟨0, rfl, ?_⟩
      rw [sub_zero, pow_zero]
      exact (Valuation.mem_integer_iff _ _).1 hx
  | succ N ih =>
    obtain ⟨T, hTf, hTO, hT⟩ := ih
    refine ⟨Set.image2 (fun r t => r + ϖ * t) R T, hRf.image2 _ hTf, ?_, ?_⟩
    · rintro _ ⟨r, hr, t, ht, rfl⟩
      exact (intL K).add_mem (hRO hr) ((intL K).mul_mem hϖO (hTO ht))
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := hR x hx
      have hle : v (x - r) ≤ v ϖ := hϖ ▸ le_ofAdd_neg_one_of_lt_one hxr
      set y := (x - r) * ϖ⁻¹ with hy
      have hyO : y ∈ intL K := by
        apply (Valuation.mem_integer_iff _ _).2
        rw [hy, map_mul, map_inv₀]
        calc v (x - r) * (v ϖ)⁻¹ ≤ v ϖ * (v ϖ)⁻¹ := mul_le_mul' hle le_rfl
          _ = 1 := mul_inv_cancel₀ h0
      obtain ⟨t, ht, hyt⟩ := hT y hyO
      refine ⟨r + ϖ * t, ⟨r, hr, t, ht, rfl⟩, ?_⟩
      have he : x - (r + ϖ * t) = ϖ * (y - t) := by
        rw [hy]; field_simp; ring
      rw [he, map_mul, pow_succ']
      exact mul_le_mul' le_rfl hyt
end GlobalTheory.SatInd.DCoset
