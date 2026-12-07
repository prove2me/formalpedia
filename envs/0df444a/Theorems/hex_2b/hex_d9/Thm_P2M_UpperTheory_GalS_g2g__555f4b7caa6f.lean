-- Prove2me | Theorems.hex_2b.hex_d9.Thm_P2M_UpperTheory_GalS_g2g__555f4b7caa6f
-- name    : P2M_UpperTheory_GalS_g2g__555f4b7caa6f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:20:27.70711+00:00
-- url     : https://prove2.me/theorems/2bd9bd32-2ece-5825-96b2-bd5ced375e6a
-- title:
--   P2 M Upper Theory Gal S g2g  555f4b7caa6f: P2 M Upper Theory Gal S g2g  555f4b7caa6f
-- statement:
--   The P2 M Upper Theory Gal S g2g  555f4b7caa6f construction uses the P2 M Upper Theory Gal S g2g  555f4b7caa6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/AdmissibleJOfRestricted.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/AdmissibleJOfRestricted.lean#L14-L16

import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_54.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_RhoBar
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG5OfLocalDuality
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleJOfParams
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLarge
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleJOfRestricted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory GlobalTheory.StringRepresentationDecomposition UpperTheory.GalC

theorem P2M_UpperTheory_GalS_g2g__555f4b7caa6f {D : D7} (h : DeRhamJumpsDistinctCondition D) : ∀ i r, GoodR D.nd i r → (D.nd.l i = D.host.g 0 ∨ D.nd.l i = D.host.g 1) →
    ∀ w ∈ placesOver D.host.E (D.nd.l i), ∀ x, D.naut.IsdRW i (AdmissibleParameterJ.rQ D i r x) w ∧
      ∀ τ₀, InducesW D.nd i τ₀ w → D.naut.jumpsW i (AdmissibleParameterJ.rQ D i r x) τ₀ = D.naut.locAutHodgeTateWeightsLevelZero i τ₀ := by sorry

alias «UpperTheory».«GalS».«g2g'» := P2M_UpperTheory_GalS_g2g__555f4b7caa6f
