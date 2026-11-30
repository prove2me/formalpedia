-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.locU_of_propW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:53:56.293425+00:00
-- url     : https://prove2.me/submissions/1879c2b4-fb75-4e05-9e1c-60002c6ad256

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_14.hex_6e.Thm_Formalism_MainNotions_N_LocalShareBounds_provedLocal_of_law

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.ArithmeticCylinders
open Formalism.BasicNotions Formalism.MainNotions Filter Topology Polynomial
variable {D : D7} {Dall Dgood : ℕ}
variable (D)
end Formalism.MainNotions.ArithmeticCylinders
namespace Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
private theorem lawL_mono' {D : D7} {eV : ∀ k, D.nd.PlG k → MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g k)))}
    {CL CL' : ℝ} (h : CL ≤ CL') (hL : lawL D eV CL) : lawL D eV CL' := by
  intro k v
  obtain ⟨h1, h2, h3⟩ := hL k v
  refine ⟨h1, fun f hf hsq => ⟨(h2 f hf hsq).1, (h2 f hf hsq).2.trans ?_⟩, h3⟩
  gcongr
end Formalism.MainNotions.N.CylinderCountFamily
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) {Dall Dgood : ∀ x i, J x i → ℕ}
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι))
    (x₃ : ℝ) (hW : ∀ x ≥ x₃, ∀ i : Fm.Ix x, Formalism.MainNotions.N.LocalShareBounds.PropW (Fm.D x i)) : LocU Fm J A := by
  unfold LocU
  intro CL x₂ hLT hO
  have hCL' : 0 ≤ max CL 0 := le_max_right _ _
  have hpos : 0 < 1 / ((max CL 0 + 1) * 2 ^ 12) :=
    div_pos one_pos (mul_pos (by linarith) (by norm_num))
  unfold Formalism.MainNotions.ArithmeticCylinders.ParO at hO
  obtain ⟨x₁, hx₁⟩ := hO _ hpos
  refine ⟨10 ^ 10, 1 / 5, by norm_num, fun _ => 0, tendsto_const_nhds, max x₁ (max x₂ x₃),
    fun x hx i ι => ?_⟩
  have hx1 : x ≥ x₁ := le_trans (le_max_left _ _) hx
  have hx2 : x ≥ x₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : x ≥ x₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hL, hA⟩ := hLT x hx2 i ι
  exact Formalism.MainNotions.N.LocalShareBounds.provedLocal_of_law (hW x hx3 i) hCL' (lawL_mono' (le_max_left CL 0) hL) hA
    (fun k => hx₁ x hx1 i k)
end Formalism.MainNotions.N.CylinderCountFamily
