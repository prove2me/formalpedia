-- Prove2me | solution 1 for GlobalTheory.BundleIsoGlue.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:42.854694+00:00
-- url     : https://prove2.me/submissions/0edc2e94-53c3-4ec0-8ce1-78e0a39ba59e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
import Theorems.hex_c8.hex_ad.Thm_GlobalTheory_BundleIsoGlue_continuous_per
import Theorems.hex_e3.hex_92.Thm_GlobalTheory_BundleIsoGlue_intVec_mem
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
import Theorems.hex_77.hex_31.Thm_GlobalTheory_FlatKernel_per_flatOf
import Theorems.hex_b0.hex_1e.Thm_GlobalTheory_entire_const_of_addSubgroup_periodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → Matrix (Fin g) (Fin g) ℂ}
  {j₁ j₂ : Fl g → Pt E g → ℂ}
namespace GlobalTheory.BundleIsoGlue
theorem _root_.solution {U U' : Set E} {ψ ψ' : Pt E g → ℂ}
    (h : IsBundleIso U τ (stdLat g) j₁ j₂ ψ) (h' : IsBundleIso U' τ (stdLat g) j₁ j₂ ψ')
    (hj : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j₁ l P ≠ 0)
    {b : E} (hb : b ∈ U) (hb' : b ∈ U') (hdet : IsUnit ((τ b).map Complex.im).det)
    (h0 : ψ (zeroSec g b) = 1) (h0' : ψ' (zeroSec g b) = 1) (z : Fin g → ℂ) :
    ψ (b, z) = ψ' (b, z) := by
  have hin : ∀ z : Fin g → ℂ, ((b, z) : Pt E g) ∈ cov U g := fun z => ⟨hb, trivial⟩
  have hin' : ∀ z : Fin g → ℂ, ((b, z) : Pt E g) ∈ cov U' g := fun z => ⟨hb', trivial⟩
  have hs : Differentiable ℂ (fun z : Fin g → ℂ => ((b, z) : Pt E g)) := by fun_prop
  have hF : Differentiable ℂ (fun z : Fin g → ℂ => ψ (b, z) / ψ' (b, z)) := by
    rw [← differentiableOn_univ]
    have d1 : DifferentiableOn ℂ (fun z : Fin g → ℂ => ψ (b, z)) Set.univ :=
      h.1.comp hs.differentiableOn fun z _ => hin z
    have d2 : DifferentiableOn ℂ (fun z : Fin g → ℂ => ψ' (b, z)) Set.univ :=
      h'.1.comp hs.differentiableOn fun z _ => hin' z
    exact (d1.mul (d2.inv fun z _ => h'.2.1 _ (hin' z))).congr fun z _ => by
      simp only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
  have hcov : ∀ w : Fin g → ℂ, ∃ gg ∈ (stdLat g).toAddSubgroup.map (perHom (τ b)),
      ∃ k ∈ per (τ b) '' Set.Icc (0 : Fl g) 1, w = gg + k := by
    intro w
    obtain ⟨x, rfl⟩ : ∃ x, per (τ b) x = w := ⟨_, GlobalTheory.FlatKernel.per_flatOf hdet w⟩
    have hfl : per (τ b) (fun i => (⌊x i⌋ : ℝ)) ∈ (stdLat g).toAddSubgroup.map (perHom (τ b)) :=
      AddSubgroup.mem_map.2 ⟨fun i => (⌊x i⌋ : ℝ), intVec_mem (fun i => ⌊x i⌋), rfl⟩
    have hfr : per (τ b) (fun i => Int.fract (x i)) ∈ per (τ b) '' Set.Icc (0 : Fl g) 1 :=
      Set.mem_image_of_mem _ ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
    refine ⟨_, hfl, _, hfr, ?_⟩
    · have hx : x = (fun i => (⌊x i⌋ : ℝ)) + fun i => Int.fract (x i) := by
        ext i
        simp
      conv_lhs => rw [hx]
      exact (perHom (τ b)).map_add _ _
  have hper : ∀ w : Fin g → ℂ, ∀ gg ∈ (stdLat g).toAddSubgroup.map (perHom (τ b)),
      ψ (b, w + gg) / ψ' (b, w + gg) = ψ (b, w) / ψ' (b, w) := by
    intro w gg hgg
    obtain ⟨l, hl, rfl⟩ := hgg
    have e := h.2.2 l hl (b, w) (hin w)
    have e' := h'.2.2 l hl (b, w) (hin' w)
    simp only [transl] at e e'
    change ψ (b, w + per (τ b) l) / ψ' (b, w + per (τ b) l) = ψ (b, w) / ψ' (b, w)
    rw [div_eq_div_iff (h'.2.1 _ (hin' _)) (h'.2.1 _ (hin' w))]
    refine mul_right_cancel₀ (hj l hl _ (hin w)) ?_
    linear_combination ψ' (b, w) * e - ψ (b, w) * e'
  obtain ⟨c, hc⟩ := GlobalTheory.entire_const_of_addSubgroup_periodic hF
    ((stdLat g).toAddSubgroup.map (perHom (τ b)))
    ((isCompact_Icc.image (continuous_per (τ b))).isBounded) hcov hper
  have e0 := hc 0
  have ez := hc z
  simp only [zeroSec] at h0 h0'
  rw [h0, h0', div_one] at e0
  rw [← e0] at ez
  exact (div_eq_one_iff_eq (h'.2.1 _ (hin' z))).1 ez
end GlobalTheory.BundleIsoGlue
