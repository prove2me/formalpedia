-- Prove2me | Theorems.hex_28.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_cn_mod
-- name    : Formalism.MainNotions.LeviCoordinates.cn_mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:51.392954+00:00
-- url     : https://prove2.me/theorems/2825e765-63ab-5536-bfb5-5bcc1b069f7a
-- title:
--   Levi Coordinates: cn mod
-- statement:
--   The Levi Coordinates construction uses the cn mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L58-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L58-L115

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_mod : ∃ c₁ cb : ℝ, 0 < c₁ ∧ 0 < cb ∧ ∀ Cd Cq : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ Cv Cres A : ℝ, 1 ≤ Cv → 1 ≤ A →
    ∃ n₁ : ℕ, ∀ (X : CData) (n₀ : ℕ) (C cε : ℝ), n₁ ≤ n₀ → 0 < cε → cε ≤ 1 / 90000 → X.HypC n₀ A C cb → X.FinVol →
      GeoC X Cres cε Cv Cd Cq →
      ∃ Mod : Set X.I.GA, MeasurableSet Mod ∧ X.ProbMod c₁ Mod ∧
        X.NearStep (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) c₁ 1 Mod ∧
        X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) Mod ∧ X.DeepInt (1 + 1) Mod := by sorry
