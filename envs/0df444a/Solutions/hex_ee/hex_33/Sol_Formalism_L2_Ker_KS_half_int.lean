-- Prove2me | solution 1 for Formalism.L2.Ker.KS.half_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T21:42:04.667892+00:00
-- url     : https://prove2.me/submissions/8aa81e08-1816-463f-aaae-ba48176b38c6

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.L2.Th1.H (cmL CmOK)
variable (a : ℕ) (b c : ℤ) (d : ℕ) (ha : 0 < a) (hd : 0 < d) (lam : ℂ) (hlam : lam ≠ 0)
namespace Formalism.L2.Ker.KS
theorem _root_.solution (x : ℤ) : (∃ m : ℤ, ((x : ℝ)) / 2 = m) ↔ Even x := by
  constructor
  · rintro ⟨m, hm⟩
    have e : ((x : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have hx : x = 2 * m := by exact_mod_cast e
    exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩
end Formalism.L2.Ker.KS
