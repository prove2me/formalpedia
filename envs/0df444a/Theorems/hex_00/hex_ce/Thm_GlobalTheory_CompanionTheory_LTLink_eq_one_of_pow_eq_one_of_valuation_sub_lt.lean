-- Prove2me | Theorems.hex_00.hex_ce.Thm_GlobalTheory_CompanionTheory_LTLink_eq_one_of_pow_eq_one_of_valuation_sub_lt
-- name    : GlobalTheory.CompanionTheory.LTLink.eq_one_of_pow_eq_one_of_valuation_sub_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:18.588907+00:00
-- url     : https://prove2.me/theorems/00ced7e1-67b1-5c36-baf3-a7d02adf9411
-- title:
--   LTLink: eq one of pow eq one of valuation sub lt
-- statement:
--   The LTLink construction uses the eq one of pow eq one of valuation sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalBridgeLubinTateField.lean#L21-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalBridgeLubinTateField.lean#L21-L49

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjective
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_52.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBridgeLubinTateField
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped GroundTheory.PAdicHodge.CyclNorms
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTLink

theorem GlobalTheory.CompanionTheory.LTLink.eq_one_of_pow_eq_one_of_valuation_sub_lt {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {m : ℕ} {ξ : K}
    (hm : v (m : K) = 1) (hξ : ξ ^ m = 1) (h : v (ξ - 1) < 1) : ξ = 1 := by sorry
