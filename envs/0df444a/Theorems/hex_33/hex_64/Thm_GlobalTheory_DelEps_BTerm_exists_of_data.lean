-- Prove2me | Theorems.hex_33.hex_64.Thm_GlobalTheory_DelEps_BTerm_exists_of_data
-- name    : GlobalTheory.DelEps.BTerm.exists_of_data
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:35.553236+00:00
-- url     : https://prove2.me/theorems/33643606-8679-558d-872d-f2c0230ee4b0
-- title:
--   BTerm: exists of data
-- statement:
--   The BTerm construction uses the exists of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsLocExtFinrankEq.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsLocExtFinrankEq.lean#L111-L116

import Mathlib
import Definitions.hex_e0.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConstantsExist_8420076794aca119
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroup
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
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
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelEps
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
attribute [instance] LocExt.fld LocExt.nf LocExt.alg LocExt.cl LocExt.algK LocExt.tow
variable {h : IsPlaceOver A v} {ψ : AddChar (v.adicCompletion K) Circle}

theorem GlobalTheory.DelEps.BTerm.exists_of_data (hc : Continuous ψ) (h1 : ψ ≠ 1) (E : LocExt h)
    (χ : (E.v'.adicCompletion E.L)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) (n : ℤ) :
    ∃ t : BTerm h ψ, t.E = E ∧ HEq t.χ χ ∧ t.n = n ∧ t.ψ' ≠ 1 := by sorry
