-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.hw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:07:28.773905+00:00
-- url     : https://prove2.me/submissions/56165539-af05-4bb8-95a6-2126a8eb62ca

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_pr
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_c5.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Hw_sub
import Theorems.hex_bd.hex_c6.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_fd
import Theorems.hex_42.hex_61.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_mono
import Theorems.hex_1e.hex_cd.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_K
import Theorems.hex_2e.hex_d3.Thm_GlobalTheory_FiltrationEquivalenceRelation_degree_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (hU : KSt E U) [FiniteDimensional ℂ U] (hπ : IsPr π U) {c0 : ℝ}
    (hC : ∀ v ∈ U, CK E v = (c0 : ℂ) • v)
    (hb : ∀ ν, ∀ y ∈ Fil E U 2, Hw E ν y → Ph E π 1 y ≠ 0 → c0 + ((p + q : ℕ) : ℝ) + 2 ≤ casK ν)
    {μ : Ix p q → ℝ} {k : ℕ} (hk : casK μ < c0 + 2 * k) {x : V} (hx : Hw E μ x) {j : ℕ}
    (hj : x ∈ Fil E U j) : x ∈ Fil E U k := by
  haveI := Fil_fd (E := E) (U := U) k
  obtain ⟨ρ, hρ⟩ := exists_pr (Fil E U k)
  have hz : Hw E μ (x - ρ x) := hx.sub (hρ.hw h (Fil_K h hU k) hx)
  have h2 : ∀ i, x - ρ x ∈ (Fil E U (k + i))ᗮ := by
    intro i
    induction i with
    | zero => exact hρ.2 x
    | succ i ih =>
      refine degree_bound (k := k + i) h hU hπ hC hb ?_ hz ih
      push_cast
      have : (0 : ℝ) ≤ i := by positivity
      linarith
  have h3 : x - ρ x ∈ Fil E U (k + j) :=
    Submodule.sub_mem _ (Fil_mono (by omega) hj) (Fil_mono (by omega) (hρ.1 x))
  have h4 := (Submodule.mem_orthogonal _ _).mp (h2 j) _ h3
  rw [inner_self_eq_zero, sub_eq_zero] at h4
  rw [h4]; exact hρ.1 x
end GlobalTheory.FiltrationEquivalenceRelation
