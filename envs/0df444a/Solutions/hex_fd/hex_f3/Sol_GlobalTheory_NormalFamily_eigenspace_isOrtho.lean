-- Prove2me | solution 1 for GlobalTheory.NormalFamily.eigenspace_isOrtho
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:46.27066+00:00
-- url     : https://prove2.me/submissions/14cdf29e-18cc-4c53-9a5d-0f31ea32fa21

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Theorems.hex_62.hex_15.Thm_GlobalTheory_NormalFamily_adjoint_apply_eq_zero
import Theorems.hex_5d.hex_56.Thm_GlobalTheory_NormalFamily_commute_sub_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.NormalFamily
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem solution {T : Module.End ℂ E} (h : Commute T (LinearMap.adjoint T)) {a b : ℂ}
    (hab : a ≠ b) : T.eigenspace a ⟂ T.eigenspace b := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro v hv w hw
  rw [Module.End.mem_eigenspace_iff] at hv hw
  have h0 : (T - a • (1 : Module.End ℂ E)) v = 0 := by simp [hv]
  have h1 := adjoint_apply_eq_zero (commute_sub_smul h a) h0
  have h2 : inner ℂ v ((T - a • (1 : Module.End ℂ E)) w) = 0 := by
    rw [← LinearMap.adjoint_inner_left, h1, inner_zero_left]
  have h3 : (T - a • (1 : Module.End ℂ E)) w = (b - a) • w := by simp [hw, sub_smul]
  rw [h3, inner_smul_right, mul_eq_zero] at h2
  exact h2.resolve_left (sub_ne_zero.2 hab.symm)
