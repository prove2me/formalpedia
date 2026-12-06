-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ExtCharU.eig_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:07.976314+00:00
-- url     : https://prove2.me/submissions/ae39f5d1-1a24-469e-b3e4-f80c9df2a3cb

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_28.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstEqOne
import Theorems.hex_0b.hex_ac.Thm_GlobalTheory_CompanionTheory_ExtCharU_pw_add
import Theorems.hex_b4.hex_8b.Thm_GlobalTheory_CompanionTheory_ExtCharU_pw_ne_zero
import Theorems.hex_e3.hex_b8.Thm_GlobalTheory_CompanionTheory_ExtCharU_dg_add
import Theorems.hex_dc.hex_14.Thm_GlobalTheory_CompanionTheory_ExtCharU_rr_smul_anti
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_CompanionTheory_ExtCharU_add_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExtCharU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.CompanionTheory.ExtCharU
theorem _root_.solution (R : Representation ℂ (Fin n → kˣ) M) {z : M} {ϖ : kˣ} {ξ : Fin n → ℂˣ}
    (hx : ∀ x : Fin n → ℤ, StrictAnti x → R (fun i => ϖ ^ x i) z = GlobalTheory.BCT.pw ξ x • z)
    (e : Fin n → ℤ) : R (dg ϖ e) z = GlobalTheory.BCT.pw ξ e • z := by
  obtain ⟨N, hN, ha⟩ := add_anti e
  have hy := hx _ (rr_smul_anti n hN)
  have hxy := hx _ ha
  have hd : (fun i => ϖ ^ (e + N • rr n) i) = dg ϖ e * (fun i => ϖ ^ (N • rr n) i) :=
    dg_add ϖ e _
  rw [hd, map_mul, Module.End.mul_apply, hy, map_smul, pw_add, mul_comm, mul_smul] at hxy
  exact smul_right_injective M (pw_ne_zero ξ (N • rr n)) hxy
end GlobalTheory.CompanionTheory.ExtCharU
