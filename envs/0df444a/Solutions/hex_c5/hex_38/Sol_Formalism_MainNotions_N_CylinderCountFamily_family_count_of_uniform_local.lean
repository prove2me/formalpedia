-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.family_count_of_uniform_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:58.218419+00:00
-- url     : https://prove2.me/submissions/097b789c-2474-481e-885e-43ee6a2475c1

import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_e3.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCount
import Theorems.hex_00.hex_65.Thm_Formalism_MainNotions_N_CylinderCountFamily_badAt_leC
import Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_FamilyNumericLemmas_kF_nonneg
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
variable (D : D7) {Dall Dgood : ℕ}
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) (Dall Dgood : ∀ x i, J x i → ℕ)
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι)) (hL : LocU Fm J A) :
    FamilyDeficitBoundOfUniformAdmissibility Fm J Dall Dgood A := by
  intro n₀ Alev C₃ c₃ cb CL x₂ hc hA hO
  obtain ⟨C, c, hc0, o, ho, x0, hloc⟩ :=
    hL CL x₂ (fun x hx i ι => ⟨(hA x hx i ι).2.1, (hA x hx i ι).2.2.2.2⟩) hO
  have key : ∀ x ≥ max x0 x₂, ∀ (i : Fm.Ix x) (ι : J x i),
      DeficitBracketBound (Fm.D x i) (Dall x i ι) (Dgood x i ι) (2 * kF c₃ * C) c (o x) := by
    intro x hx i ι
    obtain ⟨S0, S1, h0, h1, hd⟩ :=
      badAt_leC (Fm.D x i) (A x i ι) n₀ Alev C₃ c₃ cb CL hc (hA x (le_trans (le_max_right _ _) hx) i ι)
    have hl := hloc x (le_trans (le_max_left _ _) hx) i ι
    have e0 := hl 0 S0 h0
    have e1 := hl 1 S1 h1
    have hK := kF_nonneg hc
    have hD0 : (0 : ℝ) ≤ (Dall x i ι : ℝ) := Nat.cast_nonneg _
    unfold DeficitBracketBound
    calc ((Dall x i ι : ℕ) : ℝ) - (Dgood x i ι : ℝ)
        ≤ kF c₃ * (locShare _ _ 0 S0 + locShare _ _ 1 S1) * (Dall x i ι : ℝ) := hd
      _ ≤ kF c₃ * (C * br2 (Fm.D x i) c (o x) + C * br2 (Fm.D x i) c (o x)) * (Dall x i ι : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add e0 e1) hK) hD0
      _ = (2 * kF c₃ * C) * br2 (Fm.D x i) c (o x) * (Dall x i ι : ℝ) := by ring
  refine ⟨⟨2 * kF c₃ * C, c, hc0, o, ho, max x0 x₂, fun x hx i ι => key x hx i ι⟩, fun hX => ?_⟩
  obtain ⟨x1, hx1⟩ := hX (2 * kF c₃ * C) c o hc0 ho
  refine ⟨max x1 (max x0 x₂), fun x hx i ι => ?_⟩
  have h1 := key x (le_trans (le_max_right _ _) hx) i ι
  have h2 := hx1 x (le_trans (le_max_left _ _) hx) i
  have hD0 : (0 : ℝ) ≤ (Dall x i ι : ℝ) := Nat.cast_nonneg _
  unfold DeficitBracketBound at h1
  unfold ExpDeficitBound'
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hD0)
end Formalism.MainNotions.N.CylinderCountFamily
