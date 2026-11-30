-- Prove2me | solution 1 for Auto.disjoint_coneSector_outer_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:38:34.091035+00:00
-- url     : https://prove2.me/submissions/830616ab-b20e-48ed-9e25-470f2fe9df9f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_c3.hex_9b.Thm_Auto_det3_conePt_pos
public import Theorems.hex_13.hex_0f.Thm_Auto_forbidden_pairing_outer_inner

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}
namespace Auto
theorem _root_.solution (ha : 0 < a) (hh : 0 < h)
    (h12 : ∀ s ∈ I₁, ∀ t ∈ I₂, 2 * h ≤ t - s)
    (h23 : ∀ s ∈ I₂, ∀ t ∈ I₃, 2 * h ≤ t - s)
    (h34 : ∀ s ∈ I₃, ∀ t ∈ I₄, 2 * h ≤ t - s) :
    Disjoint (coneSector a h I₁ + coneSector a h I₄)
      (coneSector a h I₂ + coneSector a h I₃) := by
  rw [Set.disjoint_left]
  rintro ξ hleft hright
  obtain ⟨p, ⟨r₁, t₁, ε₁, hr₁, ht₁, he₁, rfl⟩, q, ⟨r₄, t₄, ε₄, hr₄, ht₄, he₄, rfl⟩, hpq⟩ :=
    Set.mem_add.mp hleft
  obtain ⟨u, ⟨r₂, t₂, ε₂, hr₂, ht₂, he₂, rfl⟩, v, ⟨r₃, t₃, ε₃, hr₃, ht₃, he₃, rfl⟩, huv⟩ :=
    Set.mem_add.mp hright
  have hg12 : 2 * h ≤ t₂ - t₁ := h12 t₁ ht₁ t₂ ht₂
  have hg23 : 2 * h ≤ t₃ - t₂ := h23 t₂ ht₂ t₃ ht₃
  have hg34 : 2 * h ≤ t₄ - t₃ := h34 t₃ ht₃ t₄ ht₄
  have hrp₁ : 0 < r₁ := lt_of_lt_of_le ha hr₁
  have hrp₂ : 0 < r₂ := lt_of_lt_of_le ha hr₂
  have hrp₃ : 0 < r₃ := lt_of_lt_of_le ha hr₃
  have hrp₄ : 0 < r₄ := lt_of_lt_of_le ha hr₄
  have hd₁ : 0 < det3 (conePt r₁ t₁ ε₁) (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃) :=
    det3_conePt_pos hh hrp₁ hrp₂ hrp₃ hg12 hg23 he₁ he₂ he₃
  have hd₄ : 0 < det3 (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃) (conePt r₄ t₄ ε₄) :=
    det3_conePt_pos hh hrp₂ hrp₃ hrp₄ hg23 hg34 he₂ he₃ he₄
  exact forbidden_pairing_outer_inner hd₁ hd₄ (hpq.trans huv.symm)
end Auto
