-- Prove2me | Theorems.hex_42.hex_d4.Thm_P2M_UpperTheory_V_Z_Win_Dn_end2__6df32132c822
-- name    : P2M_UpperTheory_V_Z_Win_Dn_end2__6df32132c822
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:24:48.547539+00:00
-- url     : https://prove2.me/theorems/42d440d7-e2bb-520f-9ac7-61f20b6cbd90
-- title:
--   P2 M Upper Theory V Z Win Dn end2  6df32132c822: P2 M Upper Theory V Z Win Dn end2  6df32132c822
-- statement:
--   The P2 M Upper Theory V Z Win Dn end2  6df32132c822 construction uses the P2 M Upper Theory V Z Win Dn end2  6df32132c822 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AutomorphyDescent/AutNewformW.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AutomorphyDescent/AutNewformW.lean#L54-L54

import Definitions.hex_14.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleResidualOfHyp
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_IsAutCsdA
import Definitions.hex_0b.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_LocalConditionCharacters_NewDefs
import Definitions.hex_93.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AutomorphyDescent_AutNewformW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V.Z.Win UpperTheory.GalN.V UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.Dn
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {η : G ℚ Ω →* ℤˣ}
  {Ψ : G ℚ Ω →* c.Oˣ} {σ g₁ : G ℚ Ω} {B : ValuationSubring Ω} {e : ℕ} {ι : Qbar l ≃+* ℂ}

theorem P2M_UpperTheory_V_Z_Win_Dn_end2__6df32132c822 (h : AutEnd2A c η Ψ σ g₁ B e ι) : AutEnd2A c η Ψ σ g₁ B e ι := by sorry

alias «UpperTheory».«V».«Z».«Win».«Dn».«end2'» := P2M_UpperTheory_V_Z_Win_Dn_end2__6df32132c822
