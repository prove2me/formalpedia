-- Prove2me | Theorems.hex_40.hex_5c.Thm_GlobalTheory_UPel_HT_LieType_finrank_eigSp_add_conj_eq
-- name    : GlobalTheory.UPel.HT.LieType.finrank_eigSp_add_conj_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:02.684478+00:00
-- url     : https://prove2.me/theorems/405cc919-a357-574c-b210-6f0059cfcb3a
-- title:
--   Lie Type: finrank eig Sp add conj eq
-- statement:
--   The Lie Type construction uses the finrank eig Sp add conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointEigenspaceAddConjEqMul.lean#L96-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointEigenspaceAddConjEqMul.lean#L96-L141

import Mathlib
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspaceStatement
import Definitions.hex_06.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionLatticeEqStatement
import Definitions.hex_40.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointEigenspaceAddConjEqMul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType GlobalTheory.UPel.HT.LieType.DimSum

theorem GlobalTheory.UPel.HT.LieType.finrank_eigSp_add_conj_eq (p : ℕ) [Fact p.Prime] (D : Datum p) (D' : PLat D.O D.inv)
    (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (Q : D'.La →+ (Fin D.g → ℂ)) (hQ : IsPeriod D' ρ Q)
    (τ : D.F →+* ℂ) :
    Module.finrank ℂ (eigSp (ρ.comp (algebraMap (𝓞 D.F) D.O)) τ) +
      Module.finrank ℂ (eigSp (ρ.comp (algebraMap (𝓞 D.F) D.O)) ((starRingEnd ℂ).comp τ)) = D.m * D.n := by sorry
