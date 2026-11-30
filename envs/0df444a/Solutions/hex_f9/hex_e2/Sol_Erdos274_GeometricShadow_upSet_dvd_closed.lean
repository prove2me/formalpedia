-- Prove2me | solution 1 for Erdos274.GeometricShadow.upSet_dvd_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:25.182323+00:00
-- url     : https://prove2.me/submissions/6255ffdc-f31c-453a-a602-8cb1bc69d6bd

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
theorem _root_.solution {r d e : ℕ} {S : Finset ℕ} (hd : d ∈ upSet r S) (he : e ∣ d) :
    e ∈ upSet r S := by
  rw [mem_upSet] at hd ⊢
  obtain ⟨hdr, s, hsS, hds⟩ := hd
  rw [Nat.mem_divisors] at hdr
  exact ⟨Nat.mem_divisors.mpr ⟨he.trans hdr.1, hdr.2⟩, s, hsS, he.trans hds⟩
end Erdos274.GeometricShadow
