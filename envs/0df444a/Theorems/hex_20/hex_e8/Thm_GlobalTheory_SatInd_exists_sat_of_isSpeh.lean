-- Prove2me | Theorems.hex_20.hex_e8.Thm_GlobalTheory_SatInd_exists_sat_of_isSpeh
-- name    : GlobalTheory.SatInd.exists_sat_of_isSpeh
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:43.792153+00:00
-- url     : https://prove2.me/theorems/20e8665a-ae98-5c95-835e-8acb484c638c
-- title:
--   Sat Ind: exists sat of is Speh
-- statement:
--   The Sat Ind construction uses the exists sat of is Speh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterSphericalProductSpehQuotients.lean#L574-L608
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterSphericalProductSpehQuotients.lean#L574-L608

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatInd
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)

theorem GlobalTheory.SatInd.exists_sat_of_isSpeh {a d : ℕ} (hd : 1 ≤ d) {ρ : Representation ℂ (GL (Fin a) (w.adicCompletion E)) V}
    (hs : IsSmooth ρ) (hi : ρ.IsIrreducible) {σ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W}
    (hσ : IsSpeh (IrrGL.of ρ hs hi) d σ) {B : Multiset ℂˣ} (hB : HasSatGL w σ B) :
    ∃ S, HasSatGL w ρ S ∧ ∑ k : Fin d, S.map (fun z : ℂˣ => (z : ℂ) * (qV E w : ℂ) ^ (((d : ℂ) - 1) / 2 - (k : ℕ))) =
      B.map (fun z : ℂˣ => (z : ℂ)) := by sorry
