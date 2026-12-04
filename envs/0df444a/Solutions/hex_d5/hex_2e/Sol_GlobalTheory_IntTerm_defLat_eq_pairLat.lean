-- Prove2me | solution 1 for GlobalTheory.IntTerm.defLat_eq_pairLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:08.641691+00:00
-- url     : https://prove2.me/submissions/25135896-4ce7-4270-9e70-2eb9f63d2eb2

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_07.hex_32.Thm_GlobalTheory_IntTerm_mem_defLat
import Theorems.hex_c9.hex_24.Thm_GlobalTheory_IntTerm_frameLat_mul
import Theorems.hex_fd.hex_55.Thm_GlobalTheory_SgGlob_Iota_mem_frameLat
import Theorems.hex_05.hex_8e.Thm_GlobalTheory_SgGlob_Iota_mem_span_frameLat
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_SgGlob_IsRed_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (hg : g ≠ 0) (hP : PrimIn (frameLat P) Λ) (hu : u ∈ UO E r)
    (h : Cong g Λ (P * u) P') : defLat g Λ P P' = pairLat g (P * u) P' := by
  have hg' : (g : E) ≠ 0 := Nat.cast_ne_zero.2 hg
  rw [defLat, ← frameLat_mul (P := P) hu, ← defLat]
  rw [← frameLat_mul (P := P) hu] at hP
  generalize P * u = Q at *
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := (mem_defLat x).1 hx
    obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 h2
    obtain ⟨a, ha, rfl⟩ := (Iota.mem_frameLat _ _).1 hy
    obtain ⟨a', ha', rfl⟩ := (Iota.mem_frameLat _ _).1 hy'
    have k : ((g : E)⁻¹ • (P' - Q)) *ᵥ a' ∈ frameLat ((g : E)⁻¹ • (P' - Q)) :=
      (Iota.mem_frameLat _ _).2 ⟨a', ha', rfl⟩
    have e2 : x - ((g : E)⁻¹ • (P' - Q)) *ᵥ a' = Q *ᵥ ((g : E)⁻¹ • (a + a')) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.mulVec_add,
        ← inv_smul_smul₀ hg' x, ← e, ← smul_sub]
      congr 1; abel
    rw [← sub_add_cancel x (((g : E)⁻¹ • (P' - Q)) *ᵥ a')]
    exact add_mem (Submodule.mem_sup_left (hP.2 _ (sub_mem h1 (h k))
      ((Iota.mem_span_frameLat _ _).2 ⟨_, e2.symm⟩))) (Submodule.mem_sup_right k)
  · exact (mem_defLat x).2 ⟨hP.1 hx, Submodule.mem_sup_left (by
      rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx g)⟩
  · refine (mem_defLat x).2 ⟨h hx, ?_⟩
    obtain ⟨a, ha, rfl⟩ := (Iota.mem_frameLat _ _).1 hx
    rw [Matrix.smul_mulVec, smul_inv_smul₀ hg', Matrix.sub_mulVec]
    exact sub_mem (Submodule.mem_sup_right ((Iota.mem_frameLat _ _).2 ⟨a, ha, rfl⟩))
      (Submodule.mem_sup_left ((Iota.mem_frameLat _ _).2 ⟨a, ha, rfl⟩))
end GlobalTheory.IntTerm
