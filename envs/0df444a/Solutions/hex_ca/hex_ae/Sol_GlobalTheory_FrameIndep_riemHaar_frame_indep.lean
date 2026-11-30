-- Prove2me | solution 1 for GlobalTheory.FrameIndep.riemHaar_frame_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:06:38.067815+00:00
-- url     : https://prove2.me/submissions/7d542187-150d-409a-b7d4-9c75df4a4269

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_a7.hex_b7.Thm_GlobalTheory_FrameIndep_cj_mul
import Theorems.hex_db.hex_a7.Thm_GlobalTheory_FrameIndep_isSkew_conj
import Theorems.hex_df.hex_6a.Thm_GlobalTheory_FrameIndep_trace_conj
import Theorems.hex_7d.hex_05.Thm_GlobalTheory_FrameIndep_trace_conj_mul
import Theorems.hex_f9.hex_fa.Thm_GlobalTheory_FrameIndep_gram_eq
import Theorems.hex_c3.hex_e1.Thm_GlobalTheory_FrameIndep_sgn_sq
import Theorems.hex_48.hex_06.Thm_GlobalTheory_FrameIndep_sgnMat_mul
import Theorems.hex_8a.hex_8b.Thm_GlobalTheory_FrameIndep_frame_facts
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FrameIndep_blk_cjW
import Theorems.hex_13.hex_1d.Thm_GlobalTheory_FrameIndep_cjW_cjW
import Theorems.hex_08.hex_36.Thm_GlobalTheory_FrameIndep_inner_theta
import Theorems.hex_92.hex_6b.Thm_GlobalTheory_FrameIndep_mem_comap_iff
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_FrameIndep_volume_image_of_form
import Theorems.hex_e5.hex_f2.Thm_GlobalTheory_FrameIndep_theta_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r p0 p1 : ℕ)
    (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E) (x y : Frame Ψ r), (∀ a b, cc (G a b) = G b a) →
    (∀ τ : Ψ, gram τ.1 G (mat x τ) = Matrix.diagonal fun a : Fin r => ((sgn p0 (a : ℕ) : ℝ) : ℂ)) →
    (∀ τ : Ψ, gram τ.1 G (mat y τ) = Matrix.diagonal fun a : Fin r => ((sgn p1 (a : ℕ) : ℝ) : ℂ)) →
    riemHaar Ψ G x = riemHaar Ψ G y := by
  intro E _ _ _ r p0 p1 Ψ G x y _ hx hy
  let k : Ψ → Matrix (Fin r) (Fin r) ℂ := fun τ => (mat x τ)⁻¹ * mat y τ
  let l : Ψ → Matrix (Fin r) (Fin r) ℂ := fun τ => (mat y τ)⁻¹ * mat x τ
  have fx := fun τ : Ψ => frame_facts τ.1 G (mat x τ) (hx τ)
  have fy := fun τ : Ψ => frame_facts τ.1 G (mat y τ) (hy τ)
  have hlk : ∀ τ, l τ * k τ = 1 := fun τ => by
    calc l τ * k τ = (mat y τ)⁻¹ * (mat x τ * (mat x τ)⁻¹) * mat y τ := by simp only [l, k, Matrix.mul_assoc]
      _ = 1 := by rw [(fx τ).1, Matrix.mul_one, (fy τ).2.1]
  have hkl : ∀ τ, k τ * l τ = 1 := fun τ => by
    calc k τ * l τ = (mat x τ)⁻¹ * (mat y τ * (mat y τ)⁻¹) * mat x τ := by simp only [l, k, Matrix.mul_assoc]
      _ = 1 := by rw [(fy τ).1, Matrix.mul_one, (fx τ).2.1]
  have hK : ∀ τ, (k τ)ᵀ * sgnMat r p0 * cj (k τ) = sgnMat r p1 := fun τ => by
    have := hy τ
    rw [gram_eq, ← (fx τ).2.2] at this
    refine Eq.trans ?_ this
    simp only [k, Matrix.transpose_mul, cj_mul, Matrix.mul_assoc]
  have hL : ∀ τ, (l τ)ᵀ * sgnMat r p1 * cj (l τ) = sgnMat r p0 := fun τ => by
    have := hx τ
    rw [gram_eq, ← (fy τ).2.2] at this
    refine Eq.trans ?_ this
    simp only [l, Matrix.transpose_mul, cj_mul, Matrix.mul_assoc]
  have m1 := mem_comap_iff G x hx
  have m2 := mem_comap_iff G y hy
  have hLV : ∀ Y ∈ (realLie Ψ G).comap (fromFrame y), cjW k l Y ∈ (realLie Ψ G).comap (fromFrame x) :=
    fun Y hY => (m1 _).2 fun τ => by
      rw [blk_cjW]
      exact ⟨by rw [trace_conj (hlk τ)]; exact ((m2 Y).1 hY τ).1,
        isSkew_conj (hlk τ) (hkl τ) (hK τ) ((m2 Y).1 hY τ).2⟩
  have hKV : ∀ Y ∈ (realLie Ψ G).comap (fromFrame x), cjW l k Y ∈ (realLie Ψ G).comap (fromFrame y) :=
    fun Y hY => (m2 _).2 fun τ => by
      rw [blk_cjW]
      exact ⟨by rw [trace_conj (hkl τ)]; exact ((m1 Y).1 hY τ).1,
        isSkew_conj (hkl τ) (hlk τ) (hL τ) ((m1 Y).1 hY τ).2⟩
  let L : (realLie Ψ G).comap (fromFrame y) ≃ₗ[ℝ] (realLie Ψ G).comap (fromFrame x) :=
    LinearEquiv.ofLinear ((cjW k l).restrict hLV) ((cjW l k).restrict hKV)
      (by ext1 Y; exact Subtype.ext (cjW_cjW hkl Y.1)) (by ext1 Y; exact Subtype.ext (cjW_cjW hlk Y.1))
  have hθx : ∀ Y ∈ (realLie Ψ G).comap (fromFrame x),
      cjW (fun _ => sgnMat r p0) (fun _ => sgnMat r p0) Y ∈ (realLie Ψ G).comap (fromFrame x) :=
    fun Y hY => (m1 _).2 (theta_mem Y ((m1 Y).1 hY))
  have hθy : ∀ Y ∈ (realLie Ψ G).comap (fromFrame y),
      cjW (fun _ => sgnMat r p1) (fun _ => sgnMat r p1) Y ∈ (realLie Ψ G).comap (fromFrame y) :=
    fun Y hY => (m2 _).2 (theta_mem Y ((m2 Y).1 hY))
  have hvol : ∀ s, volume (L '' s) = volume s :=
    volume_image_of_form L ((cjW _ _).restrict hθy) ((cjW _ _).restrict hθx)
      (fun Y => Subtype.ext (cjW_cjW (fun _ => sgnMat_mul r p1) Y.1))
      (fun Y => Subtype.ext (cjW_cjW (fun _ => sgnMat_mul r p0) Y.1)) (fun a b => by
        simp only [Submodule.coe_inner, LinearMap.restrict_coe_apply]
        change ⟪cjW (fun _ => sgnMat r p0) (fun _ => sgnMat r p0) (cjW k l a.1), cjW k l b.1⟫_ℝ =
          ⟪cjW (fun _ => sgnMat r p1) (fun _ => sgnMat r p1) a.1, b.1⟫_ℝ
        rw [inner_theta (fun a : Fin r => sgn p0 (a : ℕ)) (fun a => sgn_sq p0 a) _ _
            (fun t => ((m1 _).1 (hLV _ a.2) t).2),
          inner_theta (fun a : Fin r => sgn p1 (a : ℕ)) (fun a => sgn_sq p1 a) _ _
            (fun t => ((m2 _).1 a.2 t).2)]
        simp only [blk_cjW, trace_conj_mul (hlk _)])
  have hLm : Measurable (fun Y : (realLie Ψ G).comap (fromFrame y) => L Y) :=
    L.toLinearMap.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map (fun Y : (realLie Ψ G).comap (fromFrame y) => L Y) volume = volume := by
    ext s hs
    rw [Measure.map_apply hLm hs, ← hvol, Set.image_preimage_eq s L.surjective]
  have hfx : Measurable (fun Y : (realLie Ψ G).comap (fromFrame x) => fromFrame x Y.1) :=
    (fromFrame x ∘ₗ ((realLie Ψ G).comap (fromFrame x)).subtype).continuous_of_finiteDimensional.measurable
  have hcomp : (fun Y : (realLie Ψ G).comap (fromFrame x) => fromFrame x Y.1) ∘
      (fun Y : (realLie Ψ G).comap (fromFrame y) => L Y) =
      fun Y : (realLie Ψ G).comap (fromFrame y) => fromFrame y Y.1 := by
    funext Y
    funext τ
    change (mat x τ * blk (cjW k l Y.1) τ * (mat x τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ) =
      mat y τ * blk Y.1 τ * (mat y τ)⁻¹
    rw [blk_cjW]
    calc mat x τ * (k τ * blk Y.1 τ * l τ) * (mat x τ)⁻¹ =
          (mat x τ * (mat x τ)⁻¹) * mat y τ * blk Y.1 τ * (mat y τ)⁻¹ * (mat x τ * (mat x τ)⁻¹) := by
          simp only [k, l, Matrix.mul_assoc]
      _ = _ := by rw [(fx τ).1, Matrix.one_mul, Matrix.mul_one]
  have hlie : riemLie Ψ G x = riemLie Ψ G y := by
    unfold riemLie
    rw [OrthonormalBasis.addHaar_eq_volume, OrthonormalBasis.addHaar_eq_volume, ← hmap,
      Measure.map_map hfx hLm, hcomp]
  unfold riemHaar
  rw [hlie]
end GlobalTheory.FrameIndep
