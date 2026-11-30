-- Prove2me | solution 1 for Erdos274.GeometricShadow.mem_upSet_heads
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:51.636579+00:00
-- url     : https://prove2.me/submissions/fc8591e6-2766-4f17-b796-999c58bc3a7c

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Theorems.hex_1f.hex_87.Thm_Erdos274_GeometricShadow_mem_upSet

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.GeometricShadow
open Finset
namespace Erdos274.GeometricShadow
theorem _root_.solution {r d : ℕ} {H : Finset ℕ} (hr : r ≠ 0) (hH : ∀ h ∈ H, h ∣ r) :
    d ∈ upSet r (H.image fun h ↦ r / h) ↔ d ∣ r ∧ ∃ h ∈ H, h * d ∣ r := by
  rw [mem_upSet, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdr, -⟩, s, hs, hds⟩
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨hdr, h, hh, (Nat.dvd_div_iff_mul_dvd (hH h hh)).mp hds⟩
  · rintro ⟨hdr, h, hh, hhd⟩
    exact ⟨⟨hdr, hr⟩, r / h, Finset.mem_image_of_mem _ hh,
      (Nat.dvd_div_iff_mul_dvd (hH h hh)).mpr hhd⟩
end Erdos274.GeometricShadow
