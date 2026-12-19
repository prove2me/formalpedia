-- Prove2me | Theorems.hex_21.hex_21.Thm_P2M_UpperTheory_GalN_V_autQ0__56eb9ddd557c
-- name    : P2M_UpperTheory_GalN_V_autQ0__56eb9ddd557c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:35:33.434027+00:00
-- url     : https://prove2.me/theorems/21219b83-eaea-577e-87c9-a0159be5e13a
-- title:
--   P2 M Upper Theory Gal N V aut Q0  56eb9ddd557c: P2 M Upper Theory Gal N V aut Q0  56eb9ddd557c
-- statement:
--   The P2 M Upper Theory Gal N V aut Q0  56eb9ddd557c construction uses the P2 M Upper Theory Gal N V aut Q0  56eb9ddd557c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L66-L66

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
omit [NumberField F]

theorem P2M_UpperTheory_GalN_V_autQ0__56eb9ddd557c (h : IsAutQN ι r) : IsAutomorphicOverImagQuad ι r := by sorry

alias «UpperTheory».«GalN».«V».«autQ0'» := P2M_UpperTheory_GalN_V_autQ0__56eb9ddd557c
