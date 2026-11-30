-- Prove2me | solution 1 for GlobalTheory.SecRingIso.PresMul.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:19.268036+00:00
-- url     : https://prove2.me/submissions/0ffe9116-64bb-4221-bf28-eb2bfdad74ab

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)}
namespace GlobalTheory.SecRingIso
namespace PresMul
theorem _root_.solution (h : PresMul θ) (hn : 1 ≤ n) (a : H0 L' n) (m : ℕ) : ∀ (k : ℕ) (hk : 1 ≤ k),
    k = n * (m + 1) → ∃ d : H0 L' k, (∀ j, fn d j = fn a j ^ (m + 1)) ∧
      ∀ j, fn (θ k hk d) j = fn (θ n hn a) j ^ (m + 1) := by
  induction m with
  | zero =>
    intro k hk e
    obtain rfl : k = n := by simpa using e
    exact ⟨a, fun _ => by simp, fun _ => by simp⟩
  | succ m ih =>
    intro k hk e
    have h₁ : 1 ≤ n * (m + 1) := Nat.mul_pos hn (Nat.succ_pos m)
    obtain ⟨u, hu, hu'⟩ := ih _ h₁ rfl
    obtain ⟨d, hd, hd'⟩ := h.exists_mul h₁ hn hk e u a
    exact ⟨d, fun j => by rw [hd, hu, ← pow_succ], fun j => by rw [hd', hu', ← pow_succ]⟩
end PresMul
end GlobalTheory.SecRingIso
