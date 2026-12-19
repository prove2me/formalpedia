-- Prove2me | Theorems.hex_04.hex_32.Thm_UpperTheory_Gal_projectedFormsSystemPart_v0_ne
-- name    : UpperTheory.Gal.projectedFormsSystemPart.v0_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:29:41.415809+00:00
-- url     : https://prove2.me/theorems/0432922b-0981-5199-ae41-9729365bb804
-- title:
--   projected Forms System Part: v0 ne
-- statement:
--   The projected Forms System Part construction uses the v0 ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PlainTorsionPairs/IrrArithPointsAutomorphicAway.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PlainTorsionPairs/IrrArithPointsAutomorphicAway.lean#L69-L70

import Definitions.hex_97.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_WeakOfAtt
import Definitions.hex_40.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NormAbsPowUnif
import Definitions.hex_9d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinUnl
import Definitions.hex_78.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ClassicalityIrreducibleArith
import Definitions.hex_95.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_IrrArithPointsAutomorphicAway
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_4c.hex_c2.Thm_Formalism_L2_SG_Pf_GoodS_v0_ne
import Theorems.hex_63.hex_73.Thm_P2M_Formalism_BasicNotions_Examples__NZ_v0_ne_66ea0cf39782

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.W UpperTheory.V.Af UpperTheory.GalN.V UpperTheory.V.Z.Win UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open UpperTheory.V.HV (Coef)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : Resid V.frame c.O n} (B : UniversalOrdinaryDeterminantRing r) (ι : Qbar l ≃+* ℂ) (J : Ideal B.B)
variable {B ι J}
omit [IsAlgClosure L Ω]

theorem UpperTheory.Gal.projectedFormsSystemPart.v0_ne {s s' : HidaSetting l L Ω} (h : ¬ s'.p ∣ s.p) : s.v0 ≠ s'.v0 := by sorry
