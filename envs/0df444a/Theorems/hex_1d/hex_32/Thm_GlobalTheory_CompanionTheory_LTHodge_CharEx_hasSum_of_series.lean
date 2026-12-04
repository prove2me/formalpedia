-- Prove2me | Theorems.hex_1d.hex_32.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_hasSum_of_series
-- name    : GlobalTheory.CompanionTheory.LTHodge.CharEx.hasSum_of_series
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:23:36.885412+00:00
-- url     : https://prove2.me/theorems/1d327515-4e14-50a3-b48c-07a40db0fa56
-- title:
--   Char Ex: has Sum of series
-- statement:
--   The Char Ex construction uses the has Sum of series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L242-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L242-L288

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.CompanionTheory.LTHodge.CharEx.finDim
attribute [local instance] GlobalTheory.CompanionTheory.LTHodge.CharEx.valExt

theorem GlobalTheory.CompanionTheory.LTHodge.CharEx.hasSum_of_series (K : FinExt l) {π : 𝒪[↥K.1]} (hπ : Irreducible π) {z : ℕ → Om l}
    (h0 : z 0 = 0) (hv : ∀ n, valuation (Om l) (z n) < 1)
    (hs : ∀ n, algebraMap ↥K.1 (Om l) (π : ↥K.1) * z (n + 1) + z (n + 1) ^ Nat.card 𝓀[↥K.1] = z n)
    (g : ↥(GK K)) (φ : PowerSeries ↥(OL K)) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ1 : PowerSeries.coeff 1 (PowerSeries.map
        ((intEquiv K : ↥(OL K) ≃+* 𝒪[↥K.1]) : ↥(OL K) →+* 𝒪[↥K.1]) φ) =
      ((unitChar (Ω := Om l) hπ (isLubinTateSeries_ltPoly π) (gal K g) : 𝒪[↥K.1]ˣ) : 𝒪[↥K.1]))
    (hsub : PowerSeries.subst φ (ltSeries ((intEquiv K).symm π)) =
      PowerSeries.subst (ltSeries ((intEquiv K).symm π)) φ) (n : ℕ) :
    HasSum (fun k : ℕ => (((PowerSeries.coeff k φ : ↥(OL K)) : ↥K.1) : Om l) * z n ^ k)
      ((g : GQ l) (z n)) := by sorry
