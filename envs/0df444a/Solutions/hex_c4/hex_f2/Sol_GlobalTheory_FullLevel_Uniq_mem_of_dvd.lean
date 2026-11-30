-- Prove2me | solution 1 for GlobalTheory.FullLevel.Uniq.mem_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T20:37:30.007796+00:00
-- url     : https://prove2.me/submissions/5d592729-dd15-49dd-a34c-286b9462e441

import Mathlib
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSympLevel
import Definitions.hex_78.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFullSymplecticLevelStructureUniqueOfLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField GlobalTheory.FullLevel
open GlobalTheory GlobalTheory.FullLevel GlobalTheory.FullLevel.Uniq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.FullLevel.Uniq
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) {x : D.La} (h : ∀ y, (M : ℤ) ∣ D.EF x y) : ∃ u, x = M • u := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM
  choose f hf using h
  let φ : D.La →ₗ[ℤ] ℤ :=
    { toFun := f
      map_add' := fun a b => by
        apply mul_left_cancel₀ hM'
        rw [mul_add, ← hf, ← hf, ← hf, map_add]
      map_smul' := fun c a => by
        apply mul_left_cancel₀ hM'
        rw [← hf, map_smul, hf]
        simp only [smul_eq_mul, RingHom.id_apply]
        ring }
  obtain ⟨u, hu⟩ := D.unimod.2 φ
  refine ⟨u, D.unimod.1 ?_⟩
  ext w
  rw [map_nsmul, LinearMap.smul_apply, hu, hf, nsmul_eq_mul]
  rfl
end GlobalTheory.FullLevel.Uniq
