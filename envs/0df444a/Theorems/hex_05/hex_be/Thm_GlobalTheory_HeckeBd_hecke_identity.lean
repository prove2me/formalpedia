-- Prove2me | Theorems.hex_05.hex_be.Thm_GlobalTheory_HeckeBd_hecke_identity
-- name    : GlobalTheory.HeckeBd.hecke_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:39:07.334201+00:00
-- url     : https://prove2.me/theorems/05be8317-40a8-5c42-8538-caf99e9fb7da
-- title:
--   Hecke Bd: hecke identity
-- statement:
--   The Hecke Bd construction uses the hecke identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L166-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L166-L184

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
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

theorem GlobalTheory.HeckeBd.hecke_identity (k : ℕ) (g : Newform k) (p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ g.M) (z : ℍ) :
    g.a p * g.f z = (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, g.f (ofComplex (((z : ℂ) + b) / p))
      + g.χ (p : ZMod g.M) * (p : ℂ) ^ (k - 1) * g.f (ofComplex ((p : ℂ) * z)) := by sorry
