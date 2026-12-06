-- Prove2me | solution 1 for GlobalTheory.T.hecke_l_function_euler_product_convergent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:34.859621+00:00
-- url     : https://prove2.me/submissions/d6140928-4775-4059-ae93-288bc46a83cd

import Mathlib
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompat
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_1a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompatStatement
import Theorems.hex_e0.hex_57.Thm_GlobalTheory_LFun_hasProd_Lv
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_LFun_norm_val
import Theorems.hex_fb.hex_8a.Thm_GlobalTheory_LFun_summable_rpow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
end Product
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
theorem Bounded.norm_le {r : ℕ} {κ σ : ℝ} (h : Bounded T c r κ) (hs : σ ≤ s.re) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ T) {b : ℂˣ} (hb : b ∈ c w) :
    ‖(b : ℂ) * npow w (-s)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(σ - κ)) := by
  have hN : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℕ) := by exact_mod_cast one_lt_absNorm w
  rw [norm_mul, norm_npow, neg_sub, sub_eq_add_neg, Real.rpow_add (by linarith)]
  exact mul_le_mul ((h w hw).2 b hb) (Real.rpow_le_rpow_of_exponent_le hN.le (by simpa using hs)) (by positivity)
    (by positivity)
end Product
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Factor
theorem eulerPoly_cons (b : ℂˣ) (B : Multiset ℂˣ) (x : ℂ) :
    eulerPoly (b ::ₘ B) x = (1 - (b : ℂ) * x) * eulerPoly B x := by simp [eulerPoly]
end Factor
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Factor
theorem norm_eulerPoly_sub_one_le {B : Multiset ℂˣ} {x : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1)
    (h : ∀ b ∈ B, ‖(b : ℂ) * x‖ ≤ y) : ‖eulerPoly B x - 1‖ ≤ (2 ^ B.card - 1) * y := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    have h1 := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    have h2 := h b (Multiset.mem_cons_self _ _)
    have h3 : (1 : ℝ) ≤ 2 ^ B.card := one_le_pow₀ one_le_two
    have h4 : ‖eulerPoly B x‖ ≤ 2 ^ B.card := by
      have := norm_add_le (eulerPoly B x - 1) 1
      rw [sub_add_cancel, norm_one] at this
      nlinarith
    have e : eulerPoly (b ::ₘ B) x - 1 = (eulerPoly B x - 1) - (b : ℂ) * x * eulerPoly B x := by
      rw [eulerPoly_cons]; ring
    have h5 : ‖(b : ℂ) * x * eulerPoly B x‖ ≤ y * 2 ^ B.card := by
      rw [norm_mul]; exact mul_le_mul h2 h4 (norm_nonneg _) hy0
    rw [e, Multiset.card_cons, pow_succ]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
end Factor
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
theorem Bounded.norm_eulerPoly_le {r : ℕ} {κ σ : ℝ} (h : Bounded T c r κ) (hσ : κ ≤ σ) (hs : σ ≤ s.re)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ T) :
    ‖eulerPoly (c w) (npow w (-s)) - 1‖ ≤ 2 ^ r * ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(σ - κ)) := by
  refine (norm_eulerPoly_sub_one_le (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (one_lt_absNorm w).le) (by linarith)) fun b hb => h.norm_le hs hw hb).trans ?_
  have : (2 : ℝ) ^ (c w).card ≤ 2 ^ r := pow_le_pow_right₀ one_le_two (h w hw).1
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end Product
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Factor
theorem eulerPoly_ne_zero {B : Multiset ℂˣ} {x : ℂ} (h : ∀ b ∈ B, ‖(b : ℂ) * x‖ < 1) : eulerPoly B x ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h0
  have := h b hb
  rw [← sub_eq_zero.1 e] at this
  simp at this
end Factor
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
theorem Bounded.converges {r : ℕ} {κ : ℝ} (h : Bounded T c r κ) (hs : κ + 1 < s.re) : Converges T c s :=
  ⟨fun w hw => eulerPoly_ne_zero fun _ hb => (h.norm_le le_rfl hw hb).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast one_lt_absNorm w) (by linarith)),
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => h.norm_eulerPoly_le (by linarith) le_rfl w.2)
      ((summable_rpow T (σ := s.re - κ) (by linarith)).mul_left (2 ^ r))⟩
end Product
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Factor
end Factor
end GlobalTheory.LFun
end
end
section
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
namespace GlobalTheory.UnrEuler
theorem eulerProd_eq_of_param_eq_zero {K : Type} [Field K] [NumberField K]
    {T T' : Set (HeightOneSpectrum (𝓞 K))} {c : Fam K} (hT : T' ⊆ T) (h : ∀ w ∈ T, w ∉ T' → c w = 0) (s : ℂ) :
    eulerProd T' c s = eulerProd T c s := by
  have e1 := tprod_subtype T'ᶜ (fun w => locL c w s)
  have e2 := tprod_subtype Tᶜ (fun w => locL c w s)
  refine e1.trans (Eq.trans (tprod_congr fun w => ?_) e2.symm)
  by_cases h1 : w ∈ T'
  · rw [Set.mulIndicator_of_notMem (by simpa using h1), Set.mulIndicator_of_notMem (by simpa using hT h1)]
  · by_cases h2 : w ∈ T
    · rw [Set.mulIndicator_of_mem (by simpa using h1), Set.mulIndicator_of_notMem (by simpa using h2), locL,
        h w h2 h1, eulerFac_zero]
    · rw [Set.mulIndicator_of_mem (by simpa using h1), Set.mulIndicator_of_mem (by simpa using h2)]
end GlobalTheory.UnrEuler
end
section
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
namespace GlobalTheory.UnrEuler
theorem hasProd_Lv_charL_of_ramified {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ν : Chr F E) (T S₀ : Set (Pl F)) (hT : S₀ ⊆ T)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → w.under (𝓞 F) ∉ S₀ → ¬ UnrAt ν w) (s : ℂ)
    (hs : 1 < s.re) : Converges (above E T) (charFam ν) s ∧
      HasProd (fun v : {v : Pl F // v ∉ T} => Lv (charFam ν) v.1 s) (charL ν S₀ s) := by
  have hb : Bounded (above E T) (charFam ν) 1 0 := fun w _ => by
    unfold charFam
    split_ifs
    · refine ⟨by simp, fun b hb => ?_⟩
      rw [Multiset.mem_singleton.1 hb, Real.rpow_zero]
      exact (norm_val ν w).le
    · simp
  have hc : Converges (above E T) (charFam ν) s := hb.converges (by simpa using hs)
  refine ⟨hc, ?_⟩
  have e : charL ν S₀ s = LS T (charFam ν) s :=
    eulerProd_eq_of_param_eq_zero (T := above E T) (T' := above E S₀) (fun w hw => hT hw) (fun w h1 h2 => if_neg (h w h1 h2)) s
  rw [e]
  exact hasProd_Lv hc
end GlobalTheory.UnrEuler
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E) (T S₀ : Set (Pl F)), S₀ ⊆ T → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → w.under (𝓞 F) ∉ S₀ → ¬ UnrAt ν w) → ∀ s : ℂ, 1 < s.re → Converges (above E T) (charFam ν) s ∧ HasProd (fun v : {v : Pl F // v ∉ T} => Lv (charFam ν) v.1 s) (charL ν S₀ s) := by
  first | exact @GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified | exact GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified | (intros; apply GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified <;> assumption)
