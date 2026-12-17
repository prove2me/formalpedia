-- Prove2me | Theorems.hex_27.hex_ef.Thm_GlobalTheory_GramJensen_l2_twist_eq_finsum_integral_mul_exp_neg
-- name    : GlobalTheory.GramJensen.l2_twist_eq_finsum_integral_mul_exp_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:58:23.413351+00:00
-- url     : https://prove2.me/theorems/27efe06c-97d1-5fbf-bc27-7db801da5756
-- title:
--   Gram Jensen: l2 twist eq finsum integral mul exp neg
-- statement:
--   The Gram Jensen construction uses the l2 twist eq finsum integral mul exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDeterminantJensenChangeOfWeight.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDeterminantJensenChangeOfWeight.lean#L58-L60

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_aa.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimultaneousDiagonalisationPosDefHermitianStatement
import Definitions.hex_6c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSumStatement
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefOfL2DefiniteStatement
import Definitions.hex_3f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantJensenChangeOfWeight
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GramJensen
variable {S : Type} {Y : S → Type} [∀ σ, MeasurableSpace (Y σ)] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ : ∀ σ, Measure (Y σ)} {v : ∀ σ, Y σ → ι → ℂ} {w : ∀ σ, Y σ → ℝ} {C : ℝ}

theorem GlobalTheory.GramJensen.l2_twist_eq_finsum_integral_mul_exp_neg (c : ι → ℂ) :
    l2 μ (twist v w) c = ∑ᶠ σ, ∫ y, cmb v c σ y * Real.exp (-(w σ y)) ∂μ σ := by sorry
