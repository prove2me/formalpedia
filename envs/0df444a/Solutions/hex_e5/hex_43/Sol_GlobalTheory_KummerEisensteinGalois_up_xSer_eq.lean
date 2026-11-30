-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.up_xSer_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:10:12.485377+00:00
-- url     : https://prove2.me/submissions/5d25a746-9860-484b-918f-71e242ca296e

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Theorems.hex_37.hex_dc.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_add_left
import Theorems.hex_14.hex_37.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_add_right
import Theorems.hex_d2.hex_be.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_vp_vp
import Theorems.hex_a8.hex_31.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_zero_left
import Theorems.hex_af.hex_42.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_zero_right
import Theorems.hex_28.hex_63.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffPos_false_dvd
import Theorems.hex_01.hex_36.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eePos_false_dvd
import Theorems.hex_b2.hex_bf.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffSer_split
import Theorems.hex_3f.hex_24.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eeSer_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois
open GlobalTheory.KummerEisensteinGalois.UpSplit
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (N m k : ℕ) (K : Type) [Field K] [CharZero K]
    (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K), IsPrimitiveRoot ζ (N * p ^ m) → 0 < N → ¬ p ∣ N →
    1 ≤ m → 3 ≤ k → ∀ r : ℕ,
    up p (xSer N p m k ψ x t ζ) r = up p (coPt N p m k ψ x t ζ) r + xSer N p m k ψ (p * x) t ζ r := by
  intro p hp N m k K _ _ ψ x t ζ _ _ _ _ _ r
  have hp0 : 0 < p := hp.out.pos
  have hX : xSer N p m k ψ x t ζ =
      cmul ((fun n => if n = 0 then 0 else ffPos N p m k ψ x t ζ false n) + vp p (ffSer N p m k ψ ((p : ℤ) * x) t ζ))
        ((fun n => if n = 0 then 0 else eePos N p m ψ t ζ false n) + vp p (eeSer N p m ψ t ζ)) := by
    rw [xSer]
    exact congrArg₂ cmul (ffSer_split N p m k ψ x t ζ) (eeSer_split N p m ψ t ζ)
  have hA : ∀ i, p ∣ i → (fun n => if n = 0 then 0 else ffPos N p m k ψ x t ζ false n) i = 0 := by
    intro i hi; simp only; split_ifs
    · rfl
    · exact ffPos_false_dvd N p m k ψ x t ζ i hi
  have hB : ∀ i, p ∣ i → (fun n => if n = 0 then 0 else eePos N p m ψ t ζ false n) i = 0 := by
    intro i hi; simp only; split_ifs
    · rfl
    · exact eePos_false_dvd N p m ψ t ζ i hi
  rw [up, hX, cmul_add_left, cmul_add_right, cmul_add_right, cmul_zero_left p _ _ hA, cmul_zero_right p _ _ hB,
    cmul_vp_vp p hp0, up, coPt, xSer]
  ring
end GlobalTheory.KummerEisensteinGalois
