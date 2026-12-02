-- Prove2me | Theorems.hex_01.hex_8e.Thm_P2M_PI_OmLocU_UnitaryOrbitCounting_countU_of_res__c7e2cbdf823d
-- name    : P2M_PI_OmLocU_UnitaryOrbitCounting_countU_of_res__c7e2cbdf823d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:18:50.187617+00:00
-- url     : https://prove2.me/theorems/018ea6ea-ccdf-50d1-a532-d5fb8cdea5bc
-- title:
--   P2 M PI Om Loc U Unitary Orbit Counting count U of res  c7e2cbdf823d: P2 M PI Om Loc U Unitary Orbit Counting count U of res  c7e2cbdf823d
-- statement:
--   The P2 M PI Om Loc U Unitary Orbit Counting count U of res  c7e2cbdf823d construction uses the P2 M PI Om Loc U Unitary Orbit Counting count U of res  c7e2cbdf823d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/UnitaryOrbitCounting.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/UnitaryOrbitCounting.lean#L19-L21

import Mathlib
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Definitions.hex_7c.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfRes
import Definitions.hex_75.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitaryOrbitCounting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnitaryOrbitCounting
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_UnitaryOrbitCounting_countU_of_res__c7e2cbdf823d (a : ℕ) (Y : TupV (E := E) v n a) (hRes : PI.OmLocU.Red.ResAlg σ J ψ v)
    (hUN : PI.OmLocU.Orb.UnitNorm σ J ψ v Λ) : PI.OmLocU.CountU σ J ψ v Λ a Y := by sorry

alias «PI».«OmLocU».«UnitaryOrbitCounting».«countU_of_res'» := P2M_PI_OmLocU_UnitaryOrbitCounting_countU_of_res__c7e2cbdf823d
