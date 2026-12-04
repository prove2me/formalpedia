-- Prove2me | Theorems.hex_0e.hex_63.Thm_GlobalTheory_TameTwist_gaussTerm_mul
-- name    : GlobalTheory.TameTwist.gaussTerm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:05.783321+00:00
-- url     : https://prove2.me/theorems/0e63bbb2-7e98-5b6d-9275-d0ebbbdcfb43
-- title:
--   Tame Twist: gauss Term mul
-- statement:
--   The Tame Twist construction uses the gauss Term mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L92-L99

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TameTwist.gaussTerm_mul (χ ξ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (c : Eˣ) (y : E) :
    gaussTerm (χ * ξ) w c y = gaussTerm χ w c y * twInv ξ w y := by sorry
