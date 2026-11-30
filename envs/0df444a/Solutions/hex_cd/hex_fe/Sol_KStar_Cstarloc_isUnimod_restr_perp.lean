-- Prove2me | solution 1 for KStar.Cstarloc.isUnimod_restr_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:08.578886+00:00
-- url     : https://prove2.me/submissions/40c02fbd-93f9-46b5-a618-fe546ca3f01b

import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
import Definitions.hex_2a.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_UnitVector
import Theorems.hex_0c.hex_cd.Thm_KStar_Cstarloc_mem_perp
import Theorems.hex_44.hex_7d.Thm_KStar_Cstarloc_restr_apply
import Theorems.hex_b6.hex_4f.Thm_KStar_Cstarloc_unitForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] KStar.Cstarloc.restr_apply
attribute [local simp] KStar.Cstarloc.unitForm_apply


section
namespace KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]
private theorem sub_mem_perp (h : Sesq R M) (x : M) (hx : h x x = 1) (z : M) :
    z - h z x • x ∈ perp h x := by
  rw [mem_perp]
  simp [map_sub, map_smul, hx]
end KStar.Cstarloc
end

set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace KStar.Cstarloc
theorem _root_.solution (h : Sesq R M) (hh : IsHerm h) (hu : IsUnimod h) (x : M)
    (hx : h x x = 1) : IsUnimod (restr h (perp h x)) := by
  have hperp : ∀ n ∈ perp h x, h x n = 0 := fun n hn => by
    rw [mem_perp] at hn
    rw [hh n x, hn, star_zero]
  constructor
  · intro n1 n2 heq
    have hsub : ∀ m : perp h x, h m ((n1 : M) - n2) = 0 := fun m => by
      have := LinearMap.congr_fun heq m
      simp only [LinearMap.flip_apply, restr, LinearMap.domRestrict₁₂_apply] at this
      rw [map_sub, this, sub_self]
    have hxn : h x ((n1 : M) - n2) = 0 := hperp _ (Submodule.sub_mem _ n1.2 n2.2)
    have hall : LinearMap.flip h ((n1 : M) - n2) = LinearMap.flip h 0 := by
      ext z
      simp only [LinearMap.flip_apply, map_zero, LinearMap.zero_apply]
      have hz := hsub ⟨z - h z x • x, sub_mem_perp h x hx z⟩
      have hdec : h z = h (z - h z x • x) + h z x • h x := by
        rw [map_sub, map_smul, sub_add_cancel]
      rw [hdec, LinearMap.add_apply, LinearMap.smul_apply, hxn, smul_zero, add_zero]
      simpa using hz
    exact Subtype.ext (sub_eq_zero.mp (hu.1 hall))
  · intro f
    let P : M →ₗ[R] perp h x := (LinearMap.id - (LinearMap.flip h x).smulRight x).codRestrict (perp h x)
      (fun z => by simpa using sub_mem_perp h x hx z)
    obtain ⟨y, hy⟩ := hu.2 (f ∘ₗ P)
    have hPm : ∀ m : perp h x, P m = m := fun m => Subtype.ext (by simp [P, (mem_perp h x m).mp m.2])
    have hPx : P x = 0 := Subtype.ext (by simp [P, hx])
    have h1 : h x y = 0 := by
      have := LinearMap.congr_fun hy x
      simpa [hPx] using this
    have hyx : h y x = 0 := by rw [hh x y, h1, star_zero]
    refine ⟨⟨y, (mem_perp h x y).mpr hyx⟩, ?_⟩
    ext m
    have := LinearMap.congr_fun hy m
    simp [restr, hPm] at this ⊢
    exact this
end KStar.Cstarloc
