-- Prove2me | Theorems.hex_3c.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_isPsh_two_mul_sub_log_nz_edaaa3b5c128
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_isPsh_two_mul_sub_log_nz_edaaa3b5c128
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:56.360553+00:00
-- url     : https://prove2.me/theorems/3ccdb5bb-49d6-59a1-887e-d2cc880f70d9
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum is Psh two mul sub log nz edaaa3b5c128: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum is Psh two mul sub log nz edaaa3b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum is Psh two mul sub log nz edaaa3b5c128 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum is Psh two mul sub log nz edaaa3b5c128 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L187-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L187-L226

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_isPsh_two_mul_sub_log_nz_edaaa3b5c128 (A : HermDatum Em Ψ N j) (hj : j ≤ N) {d : ℕ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (per : (Fin d → ℂ) → Ψ → Matrix (Fin N) (Fin N) ℂ)
    (I : Submodule (𝓞 Em) (Fin N → Em)) (φ : (Fin d → ℂ) → ℝ) (hI : ∃ ρ v, IsNzFamily I ρ v)
    (hH : HodgeAlong A hj per I φ U) :
    IsPsh U fun w => 2 * φ w - Real.log (A.nz hj (per w) I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«isPsh_two_mul_sub_log_nz» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_isPsh_two_mul_sub_log_nz_edaaa3b5c128
