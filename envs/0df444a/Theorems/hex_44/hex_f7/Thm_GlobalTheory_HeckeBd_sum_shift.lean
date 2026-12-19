-- Prove2me | Theorems.hex_44.hex_f7.Thm_GlobalTheory_HeckeBd_sum_shift
-- name    : GlobalTheory.HeckeBd.sum_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:44:06.690154+00:00
-- url     : https://prove2.me/theorems/44f73d37-6043-522a-8aaa-11618ca5f58d
-- title:
--   Hecke Bd: sum shift
-- statement:
--   The Hecke Bd construction uses the sum shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L81-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L81-L133

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
import Theorems.hex_bf.hex_56.Thm_Formalism_CountingSumsFrames_IntervalBounds_sum_shift
import Theorems.hex_43.hex_4f.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_sum_shift
import Theorems.hex_91.hex_96.Thm_Formalism_InvariantFactorPaths_L4_sum_shift
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_20.hex_05.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_sum_shift
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_12.hex_c1.Thm_GlobalTheory_PrimeToNormalVanishing_sum_shift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section
open GlobalTheory GlobalTheory.HeckeBd

theorem GlobalTheory.HeckeBd.sum_shift (k : ℕ) (g : Newform k) (p : ℕ) (hp : p.Prime) (z : ℍ) :
    HasSum (fun n : ℕ => (p : ℂ) * g.a (p * n) * Function.Periodic.qParam 1 z ^ n)
      (∑ b ∈ Finset.range p, g.f (ofComplex (((z : ℂ) + b) / p))) := by sorry
