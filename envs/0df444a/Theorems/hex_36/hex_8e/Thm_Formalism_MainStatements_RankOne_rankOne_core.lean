-- Prove2me | Theorems.hex_36.hex_8e.Thm_Formalism_MainStatements_RankOne_rankOne_core
-- name    : Formalism.MainStatements.RankOne.rankOne_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:24.160678+00:00
-- url     : https://prove2.me/theorems/368ebddd-5746-5859-8ffa-36eb5be5ebb6
-- title:
--   Rank One: rank One core
-- statement:
--   The Rank One construction uses the rank One core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/FrameBesselBoundOfLargeConstants.lean#L115-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/FrameBesselBoundOfLargeConstants.lean#L115-L211

import Definitions.hex_12.hex_09.Def_CompanionTheory_AutomorphicTheory_RankOneTori_Factor
import Definitions.hex_44.hex_e3.Def_CompanionTheory_AutomorphicTheory_RankOneTori_BeRankScale
import Definitions.hex_17.hex_4c.Def_CompanionTheory_AutomorphicTheory_RankOneTori_NzTranslate
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_bb.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OneBesselTor
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
import Definitions.hex_f4.hex_bb.Def_CompanionTheory_AutomorphicTheory_RankOneTori_FrameBesselBoundOfLargeConstants
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.FourierDecayAlt Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.L2.SG.Pf.OBT Formalism.BasicNotions
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}

theorem Formalism.MainStatements.RankOne.rankOne_core (hKD : Pv.AmpDD.KDense) (L : LocBessel k r) {κ₀ h : ℝ} (hκ₀ : 0 < κ₀) (hc : L.c = cOfDpsi (κ₀ : ℂ))
    (h0 : L.κN ≠ 0) (h1 : L.κN ≠ ⊤) (hg : Formalism.QuantumDeterminants.GapAtLeast L.ε L.lam h) (hO : ThreeDimData.GapOK k r h)
    (hC : Pv.AmpDD.GapCell k r h) :
    ∃ (Φ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (L.Wq →L[ℂ] L.Wp)) (Ψ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → Measure (PairSp k r) → (L.Wq →L[ℂ] L.Wp))
      (Λ₀ : (L.Hs →L[ℂ] L.Wp) → (L.Wq →L[ℂ] L.Hs) → ℂ) (Λ : (L.Hs →L[ℂ] L.Wp) → (L.Wq →L[ℂ] L.Hs) → ℝ → ℝ → ℂ),
      (∀ P Q, IsKFinPair L P Q → HasBData L (coefH L P Q) (Λ₀ P Q) Φ Ψ) ∧
      (∀ P Q (κ τ : ℝ), 0 < κ → 0 < τ → IsKFinPair L P Q →
        HasBData L (fun x => coefH L P Q (cj k r κ τ x)) (Λ P Q κ τ) Φ Ψ) ∧
      (∀ (κ τ : ℝ), 0 < κ → 0 < τ → ∀ P Q, IsKFinPair L P Q → Λ₀ P Q ≠ 0 →
        ∃ P₁ Q₁, IsKFinPair L P₁ Q₁ ∧ Λ P₁ Q₁ κ τ ≠ 0) := by sorry
