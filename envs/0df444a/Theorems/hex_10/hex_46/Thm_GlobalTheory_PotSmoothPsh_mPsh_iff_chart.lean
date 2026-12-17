-- Prove2me | Theorems.hex_10.hex_46.Thm_GlobalTheory_PotSmoothPsh_mPsh_iff_chart
-- name    : GlobalTheory.PotSmoothPsh.mPsh_iff_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:10:05.90347+00:00
-- url     : https://prove2.me/theorems/1046e503-36d9-50c5-ae0d-6f455682f5d7
-- title:
--   Pot Smooth Psh: m Psh iff chart
-- statement:
--   The Pot Smooth Psh construction uses the m Psh iff chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L58-L67

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
variable {σ : F →+* ℂ} {m : Var.Met Y σ Δ}

theorem GlobalTheory.PotSmoothPsh.mPsh_iff_chart (hm : Var.mSmooth Y σ Δ m) :
    Var.mPsh Y σ Δ m 0 ↔ ∀ (c : AlgChart Y.str σ Y.dim) (y : Pts Y σ), y ∈ c.e.source →
      ∀ ξ, 0 ≤ c.levi (m.wt (Var.eqn Δ y)) y ξ := by sorry
