-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.levelCond_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:27:11.999551+00:00
-- url     : https://prove2.me/submissions/b7b97284-6624-4791-bfc0-8f11df86f88d

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_85.hex_bc.Thm_Formalism_ExponentWindows_isSat_pow_of_unitDist
import Theorems.hex_48.hex_2e.Thm_Formalism_ExponentWindows_linExt_eq_zero_of_mem_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) {d : ℕ} {p : PowerSeries O}
    (hp : UnitDist ϖ d p) (H b : ℕ) (k : Kind) (V : Submodule O (Fin r → O))
    (y : Fin r → PowerSeries O) (h : LevelCond ϖ p H b k V y) (g : (Fin r → O) →ₗ[O] O)
    (hg : k = Kind.up → ∀ v ∈ V, g v = 0) : p ^ H ∣ linExt g y := by
  cases k with
  | thin =>
    obtain ⟨N, z, hz⟩ := h
    apply isSat_pow_of_unitDist ϖ hϖ d p hp _ N
    have h1 := congrArg (linExt g) hz
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [h1]
    exact dvd_mul_right _ _
  | up =>
    obtain ⟨N, c, z, hc, hz⟩ := h
    apply isSat_pow_of_unitDist ϖ hϖ d p hp _ N
    have h1 := congrArg (linExt g) hz
    rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      linExt_eq_zero_of_mem_ext g V (hg rfl) c hc, mul_zero, zero_add] at h1
    rw [h1]
    exact dvd_mul_right _ _
  | down =>
    obtain ⟨N, c, z, _, hz⟩ := h
    apply isSat_pow_of_unitDist ϖ hϖ d p hp _ N
    have h1 := congrArg (linExt g) hz
    rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
    rw [h1]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.le_add_right H b)) _)
end Formalism.ExponentWindows.E.LC
