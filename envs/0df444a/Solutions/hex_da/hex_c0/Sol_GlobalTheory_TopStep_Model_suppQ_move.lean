-- Prove2me | solution 1 for GlobalTheory.TopStep.Model.suppQ_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:11.75473+00:00
-- url     : https://prove2.me/submissions/d3d509a8-b1a4-43a4-b240-90fb0dff1c9e

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_09.hex_15.Thm_GlobalTheory_TopStep_Model_move_small
import Theorems.hex_16.hex_70.Thm_GlobalTheory_TopStep_intAt_nat
import Theorems.hex_a8.hex_d6.Thm_GlobalTheory_TopStep_intAt_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
theorem solution {P : HeightOneSpectrum (𝓞 X.E)} {M e : ℕ} {κ : GLint X.E (R.N R.m) P} (hκ : κ ∈ prinCong _ P (2 * M + e))
    {y : HomE X.E (R.N (m2 + 1)) (R.N R.m)} (hy : SuppQ P M y) : SuppQ P M (κ.1.toLinearMap ∘ₗ y) := by
  intro s
  obtain ⟨hC, hL⟩ := hy s
  have hp : IntAt P ((qOf P : X.E) ^ (M + e)) := intAt_pow (intAt_nat _) _
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨z, hz, e1⟩ := move_small hκ hy s (Br.iC (N_m_succ R) i)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1]
    exact (hC i).add (hp.mul hz)
  · obtain ⟨z, hz, e1⟩ := move_small hκ hy s (Br.iL (N_m_succ R))
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1, mul_add]
    exact hL.add ((intAt_pow (intAt_nat _) M).mul (hp.mul hz))
