-- Prove2me | solution 1 for CityOkamoto.witness_collision
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:04.168023+00:00
-- url     : https://prove2.me/submissions/af1d58e7-0f02-4d3f-9c3d-dc90627b1abe

import Mathlib
import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity

namespace OkaPfWC

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

theorem witness_collision [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (W : G)
    (x₁ x₂ y₁ y₂ : ZMod p)
    (hxy : g ^ x₁.val * W ^ x₂.val = g ^ y₁.val * W ^ y₂.val) (hne : y₂ ≠ x₂) :
    W = g ^ ((x₁ - y₁) * (y₂ - x₂)⁻¹).val := by
  obtain ⟨w, rfl⟩ := exists_gpow hg W
  simp only [gpow_mul hg.orderOf_eq, ← gpow_add hg.orderOf_eq] at hxy
  have e := gpow_injective hg.orderOf_eq hxy
  have hd : (y₂ - x₂) * (y₂ - x₂)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 hne)
  congr 2
  linear_combination (-w) * hd + (-(y₂ - x₂)⁻¹) * e

end OkaPfWC

open CityOkamoto CryptologyCity

theorem solution {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (W : G) (x₁ x₂ y₁ y₂ : ZMod p)
    (hxy : g ^ x₁.val * W ^ x₂.val = g ^ y₁.val * W ^ y₂.val) (hne : y₂ ≠ x₂) :
    W = g ^ ((x₁ - y₁) * (y₂ - x₂)⁻¹).val :=
  OkaPfWC.witness_collision hg W x₁ x₂ y₁ y₂ hxy hne

