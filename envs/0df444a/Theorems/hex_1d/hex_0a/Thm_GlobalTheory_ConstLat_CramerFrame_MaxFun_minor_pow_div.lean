-- Prove2me | Theorems.hex_1d.hex_0a.Thm_GlobalTheory_ConstLat_CramerFrame_MaxFun_minor_pow_div
-- name    : GlobalTheory.ConstLat.CramerFrame.MaxFun.minor_pow_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:25:02.881927+00:00
-- url     : https://prove2.me/theorems/1d0aecd2-49c0-52ae-bf10-93bb7eb83c99
-- title:
--   Max Fun: minor pow div
-- statement:
--   The Max Fun construction uses the minor pow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRegularMinorNorms.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRegularMinorNorms.lean#L80-L92

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularMinorNorms
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame GlobalTheory.ConstLat.CramerFrame.MaxFun

theorem GlobalTheory.ConstLat.CramerFrame.MaxFun.minor_pow_div {K L : Type} [Field K] [Field L] (φ : K →+* L) {g : ℕ} (H : Matrix (Fin (g + g)) (Fin g) L)
    (T : Matrix (Fin g) (Fin g) K) (d : Fin g → Kˣ) (hT : T.BlockTriangular id) (hd : ∀ i, T i i = d i) (m : ℕ)
    (γ : Fin g → K) (r : Fin g → L) (hγ : ∀ i, φ (γ i ^ m) * r i ≠ 0) (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)) :
    minorAt H k hk τ ^ m / ∏ i : Fin k, r (Fin.castLE hk i) = minorAt (H * (T.map φ)⁻¹) k hk τ ^ m *
      ∏ i : Fin k, φ (γ (Fin.castLE hk i) * d (Fin.castLE hk i)) ^ m /
        (φ (γ (Fin.castLE hk i) ^ m) * r (Fin.castLE hk i)) := by sorry
