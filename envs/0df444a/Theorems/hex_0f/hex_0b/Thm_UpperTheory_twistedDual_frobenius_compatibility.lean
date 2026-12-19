-- Prove2me | Theorems.hex_0f.hex_0b.Thm_UpperTheory_twistedDual_frobenius_compatibility
-- name    : UpperTheory.twistedDual_frobenius_compatibility
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:48:33.234749+00:00
-- url     : https://prove2.me/theorems/0f0b02fe-440b-5e7d-8cf5-c3c1b39da88a
-- title:
--   Upper Theory: twisted Dual frobenius compatibility
-- statement:
--   The Upper Theory construction uses the twisted Dual frobenius compatibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TwistedDualFrobeniusCompatibility.lean#L211-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TwistedDualFrobeniusCompatibility.lean#L211-L234

import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeDualRep
import Definitions.hex_51.hex_ae.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CyclotomicBarContinuous
import Definitions.hex_a1.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TwistedDualFrobeniusCompatibility
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Af.Gu UpperTheory.V.Published GlobalTheory.MonoConj
open scoped Matrix

theorem UpperTheory.twistedDual_frobenius_compatibility :
    IsoOfFrob → PolOfFrob := by sorry
