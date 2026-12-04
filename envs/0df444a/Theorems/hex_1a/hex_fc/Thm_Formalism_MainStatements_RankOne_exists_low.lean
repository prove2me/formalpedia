-- Prove2me | Theorems.hex_1a.hex_fc.Thm_Formalism_MainStatements_RankOne_exists_low
-- name    : Formalism.MainStatements.RankOne.exists_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:53.774765+00:00
-- url     : https://prove2.me/theorems/1afc0487-7d39-579a-87c3-6a39ac0f48a1
-- title:
--   Rank One: exists low
-- statement:
--   The Rank One construction uses the exists low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/FrameBesselBoundOfLargeConstants.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/FrameBesselBoundOfLargeConstants.lean#L101-L108

import Definitions.hex_12.hex_09.Def_CompanionTheory_AutomorphicTheory_RankOneTori_Factor
import Definitions.hex_44.hex_e3.Def_CompanionTheory_AutomorphicTheory_RankOneTori_BeRankScale
import Definitions.hex_17.hex_4c.Def_CompanionTheory_AutomorphicTheory_RankOneTori_NzTranslate
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_bb.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OneBesselTor
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
import Definitions.hex_f4.hex_bb.Def_CompanionTheory_AutomorphicTheory_RankOneTori_FrameBesselBoundOfLargeConstants
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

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

theorem Formalism.MainStatements.RankOne.exists_low {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} (h : IsDSHpk k r ε lam σ) : ∃ w : H, IsLowUnitH k r ε lam σ w := by sorry
