-- Prove2me | Theorems.hex_1a.hex_ca.Thm_GlobalTheory_ThetaRank_CxDat_exists_smul_mem_range
-- name    : GlobalTheory.ThetaRank.CxDat.exists_smul_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:01:12.862506+00:00
-- url     : https://prove2.me/theorems/1aca0fb7-0907-5727-8433-feca47a9a5f8
-- title:
--   Cx Dat: exists smul mem range
-- statement:
--   The Cx Dat construction uses the exists smul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L180-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L180-L199

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
attribute [instance] CxDat.nM CxDat.iM CxDat.fM CxDat.nW CxDat.iW CxDat.fW
open GlobalTheory.ThetaRank.CxDat
variable {A M W : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W] (Z : CxDat A M W)

theorem GlobalTheory.ThetaRank.CxDat.exists_smul_mem_range [IsDomain A] [IsPrincipalIdealRing A] {S : Submodule A W} {θ : M →ₗ[A] W} {e : W →ₗ[A] W}
    (h1 : Z.OrthSum S) (h2 : Z.PosScalar θ) (h3 : Z.GoodProj S e) {y : W} (hy : y ∈ S) :
    ∃ c : A, c ≠ 0 ∧ c • e y ∈ LinearMap.range (e ∘ₗ θ) := by sorry
