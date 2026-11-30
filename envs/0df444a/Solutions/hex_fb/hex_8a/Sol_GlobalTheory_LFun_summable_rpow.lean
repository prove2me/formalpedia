-- Prove2me | solution 1 for GlobalTheory.LFun.summable_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:42:48.196852+00:00
-- url     : https://prove2.me/submissions/8dcd82e4-e47a-43a6-8f52-150e3f1bdf54

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Theorems.hex_ae.hex_90.Thm_GlobalTheory_countable_ideal_and_summable_absNorm_rpow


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
theorem _root_.solution (T : Set (HeightOneSpectrum (𝓞 K))) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun w : {w // w ∉ T} => ((Ideal.absNorm w.1.asIdeal : ℕ) : ℝ) ^ (-σ) :=
  ((GlobalTheory.countable_ideal_and_summable_absNorm_rpow K).2 σ hσ).2.subtype {w | w ∉ T}
end GlobalTheory.LFun
