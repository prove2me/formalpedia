-- Prove2me | solution 1 for GlobalTheory.LevGlue.vals_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:26.13237+00:00
-- url     : https://prove2.me/submissions/f95ad8ee-85b2-4542-b03b-d4906eb32d31

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_20.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevels
import Theorems.hex_3a.hex_28.Thm_GlobalTheory_LevGlue_der_pow_val
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow
import Theorems.hex_38.hex_ad.Thm_GlobalTheory_KumDlog_Lev_int
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_05.hex_09.Thm_GlobalTheory_KumDlog_qq_mem_Lev
import Theorems.hex_19.hex_04.Thm_GlobalTheory_KumDlog_qq_pow
import Theorems.hex_9a.hex_2a.Thm_GlobalTheory_KumDlog_zeta_mem_Lev
import Theorems.hex_5a.hex_59.Thm_GlobalTheory_KumDlog_zeta_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevGlue
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.LevGlue
theorem _root_.solution (T : Tower p Ω) (hp : (p : Ω) ≠ 0) {m n : ℕ} (hmn : m ≤ n) {dz dq : Ω → Ω}
    (hz : IsDer (Lev T n) dz) (hq : IsDer (Lev T n) dq) (hv : Vals T n dz dq) : Vals T m dz dq := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hS := Lev_int T (m + j)
  have zm := zeta_mem_Lev T (m + j)
  have qm := qq_mem_Lev T (m + j)
  have z0 : ∀ {D : Ω → Ω} {x : Ω}, IsInt p (D x) → IsInt p (D x - 0 * x / (p : Ω) ^ (m + j)) :=
    fun h => int_congr h (by ring)
  have z1 : ∀ {D : Ω → Ω} {y : Ω}, IsInt p (D y - 0 * y / (p : Ω) ^ m) → IsInt p (D y) :=
    fun h => int_congr h (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := der_pow_val hz hS hp zm hv.1
    rwa [zeta_pow] at this
  · have := z1 (der_pow_val hz hS hp qm (z0 hv.2.1))
    rwa [qq_pow] at this
  · have := z1 (der_pow_val hq hS hp zm (z0 hv.2.2.1))
    rwa [zeta_pow] at this
  · have := der_pow_val hq hS hp qm hv.2.2.2
    rwa [qq_pow] at this
end GlobalTheory.LevGlue
