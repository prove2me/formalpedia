-- Prove2me | Theorems.hex_36.hex_97.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_apply_eq_smul
-- name    : GlobalTheory.CompanionTheory.LTHodge.CharEx.apply_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:21:49.455889+00:00
-- url     : https://prove2.me/theorems/3697f425-5973-5ffd-b6ed-0ef6f1d80eb2
-- title:
--   Char Ex: apply eq smul
-- statement:
--   The Char Ex construction uses the apply eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L147-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L147-L156

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GroundTheory.PAdicHodge
open scoped GroundTheory.PAdicHodge.CyclNorms
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTHodge.CharEx
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω]
  [Algebra K Ω] [ValuativeExtension K Ω]
variable {π : 𝒪[K]}
variable [TopologicalSpace Ω] [IsValuativeTopology Ω] [Algebra.IsAlgebraic K Ω]
variable [IsSepClosed Ω] {f : PowerSeries 𝒪[K]} (hπ : Irreducible π) (hf : IsLubinTateSeries π f)

theorem GlobalTheory.CompanionTheory.LTHodge.CharEx.apply_eq_smul (g : Ω ≃ₐ[K] Ω) {n : ℕ} {x : IdealPoint Ω (lubinTateFormalGroup hπ hf)}
    (hx : x ∈ lubinTateTorsion Ω hf n) :
    g x.val = (((unitChar hπ hf g : 𝒪[K]ˣ) : 𝒪[K]) • x).val := by sorry
