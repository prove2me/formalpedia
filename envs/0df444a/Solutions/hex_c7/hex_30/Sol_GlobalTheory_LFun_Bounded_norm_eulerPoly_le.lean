-- Prove2me | solution 1 for GlobalTheory.LFun.Bounded.norm_eulerPoly_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:10.919881+00:00
-- url     : https://prove2.me/submissions/9e372c7e-e36f-423f-acd6-f15be8bf6dd6

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Theorems.hex_5f.hex_5a.Thm_GlobalTheory_LFun_norm_eulerPoly_sub_one_le
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
namespace GlobalTheory.LFun
namespace Bounded
theorem _root_.solution {r : ℕ} {κ σ : ℝ} (h : Bounded T c r κ) (hσ : κ ≤ σ) (hs : σ ≤ s.re)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ T) :
    ‖eulerPoly (c w) (npow w (-s)) - 1‖ ≤ 2 ^ r * ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(σ - κ)) := by
  refine (norm_eulerPoly_sub_one_le (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (one_lt_absNorm w).le) (by linarith)) fun b hb => h.norm_le hs hw hb).trans ?_
  have : (2 : ℝ) ^ (c w).card ≤ 2 ^ r := pow_le_pow_right₀ one_le_two (h w hw).1
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end Bounded
end GlobalTheory.LFun
