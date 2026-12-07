-- Prove2me | Theorems.hex_05.hex_cb.Thm_GlobalTheory_DelEps_tateEps_eq_localEpsilon_half
-- name    : GlobalTheory.DelEps.tateEps_eq_localEpsilon_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:08.514083+00:00
-- url     : https://prove2.me/theorems/05cbbb91-529a-5ce0-8391-b94d5623caf2
-- title:
--   Del Eps: tate Eps eq local Epsilon half
-- statement:
--   The Del Eps construction uses the tate Eps eq local Epsilon half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonFactorsAtOneHalf.lean#L140-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonFactorsAtOneHalf.lean#L140-L185

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_19.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTateEpsTateEpsAndNeZero
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_21.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorsAtOneHalf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.DelEps.GaussBridge

theorem GlobalTheory.DelEps.tateEps_eq_localEpsilon_half : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), Continuous ψ →
    ψ ≠ 1 → ∀ χ : Fˣ →* ℂˣ, IsSmoothChar χ → tateEps ψ χ = GroundTheory.LocalField.localEpsilon χ ψ (1 / 2) := by sorry
