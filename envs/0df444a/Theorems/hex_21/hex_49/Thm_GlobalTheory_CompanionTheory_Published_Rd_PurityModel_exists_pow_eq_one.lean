-- Prove2me | Theorems.hex_21.hex_49.Thm_GlobalTheory_CompanionTheory_Published_Rd_PurityModel_exists_pow_eq_one
-- name    : GlobalTheory.CompanionTheory.Published.Rd.PurityModel.exists_pow_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:23.385767+00:00
-- url     : https://prove2.me/theorems/2149b014-cbbf-5391-bb06-7f046a37b35c
-- title:
--   Purity Model: exists pow eq one
-- statement:
--   The Purity Model construction uses the exists pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean#L15-L50

import Mathlib
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_RegularAlgebraicPurity
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Definitions.hex_6a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEqMulMultOfUnits
import Definitions.hex_f1.hex_fc.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
import Theorems.hex_14.hex_07.Thm_Formalism_L2_Col_UnipMod_exists_pow_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published GlobalTheory.CompanionTheory.Published.Rd GlobalTheory.CompanionTheory.Published.Rd.PurityModel

theorem GlobalTheory.CompanionTheory.Published.Rd.PurityModel.exists_pow_eq_one {E : Type} [Field E] [NumberField E] (ψ : (Af E)ˣ →* ℂˣ) (hψ : Continuous ψ) (θ : (𝓞 E)ˣ) :
    ∃ k : ℕ, 0 < k ∧ ψ (finUnit θ) ^ k = 1 := by sorry
