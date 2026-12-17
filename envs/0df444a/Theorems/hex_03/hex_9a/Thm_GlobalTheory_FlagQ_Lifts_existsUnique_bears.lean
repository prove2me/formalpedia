-- Prove2me | Theorems.hex_03.hex_9a.Thm_GlobalTheory_FlagQ_Lifts_existsUnique_bears
-- name    : GlobalTheory.FlagQ.Lifts.existsUnique_bears
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:55:39.596477+00:00
-- url     : https://prove2.me/theorems/039ac604-2a45-5b1a-9834-c001fecd12e8
-- title:
--   Lifts: exists Unique bears
-- statement:
--   The Lifts construction uses the exists Unique bears property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean#L142-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean#L142-L167

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FlagQ GlobalTheory.FlagQ.Lifts
variable {ι : Type} [Fintype ι] {N : ℕ}
variable {Y : Var ℚ}

theorem GlobalTheory.FlagQ.Lifts.existsUnique_bears (ι : Type) [Fintype ι] (N : ℕ) (Y : Var ℚ) (j : Y.X ⟶ Fl ι N)
    (hj : IsPullback j Y.str (flStr ι N) (spMap (algebraMap ℤ ℚ)))
    (E' : Fr (ratOf Y) (fun _ : ι => N) (fun _ => N)) (hE : ∀ y A', A' ∈ E'.S y ↔ IsFrame j y A')
    (φ : (proj ℚ 0).Fn →ₐ[ℚ] Y.Fn) (hφ : (ratOf (proj ℚ 0)).IsHom (ratOf Y) φ (toPt Y))
    (K : Type) [Field K] (x : Sp K ⟶ (proj ℚ 0).X) (A : Mat (fun _ : ι => N) (proj ℚ 0).Fn)
    (hA : A ∈ (triv ι N).S (x (IsLocalRing.closedPoint K))) (h : Mat (fun _ : ι => N) K) (hh : Par 0 ⊤ h) :
    ∃! p : Sp K ⟶ Y.X, p ≫ toPt Y = x ∧ Bears E' φ A h p := by sorry
