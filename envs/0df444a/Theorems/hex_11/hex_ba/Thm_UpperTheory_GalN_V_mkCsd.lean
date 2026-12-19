-- Prove2me | Theorems.hex_11.hex_ba.Thm_UpperTheory_GalN_V_mkCsd
-- name    : UpperTheory.GalN.V.mkCsd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:47:08.87141+00:00
-- url     : https://prove2.me/theorems/11ba2d8b-7ea3-5bef-8ec1-76eddaef5a8d
-- title:
--   V: mk Csd
-- statement:
--   The V construction uses the mk Csd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L59-L59

import Definitions.hex_70.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_UnlAway
import Definitions.hex_66.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_IsAutQ
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
variable {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}

theorem UpperTheory.GalN.V.mkCsd [IsCMField F] (h : AutCsd0 ι r) (_ : Continuous r → Wit ι r) : IsAutCsd ι r := by sorry
