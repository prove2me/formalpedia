-- Prove2me | Theorems.hex_0b.hex_47.Thm_GlobalTheory_DualGrLine_quotGram_chg_dualGram
-- name    : GlobalTheory.DualGrLine.quotGram_chg_dualGram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:25:17.599612+00:00
-- url     : https://prove2.me/theorems/0b4731d4-f142-58ec-a04d-0de13018f005
-- title:
--   Dual Gr Line: quot Gram chg dual Gram
-- statement:
--   The Dual Gr Line construction uses the quot Gram chg dual Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualFlagGradedIsometric.lean#L39-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualFlagGradedIsometric.lean#L39-L95

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_5f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnSeqShortExact
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_21.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometric
import Definitions.hex_49.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagGradedIsometric
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DualGrLine
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}

theorem GlobalTheory.DualGrLine.quotGram_chg_dualGram {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    {G T : Matrix (m ⊕ l) (m ⊕ l) ℂ} {U : Matrix (m ⊕ l) l ℂ} {T₀ : Matrix l l ℂ} (hG : G.PosDef)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det)
    (hU : Tᵀ * U = Matrix.of fun u i => Sum.elim (fun _ => (0 : ℂ)) (fun j => T₀ i j) u) :
    quotGram (chg T (dualGram G)) = chg T₀ (dualGram (chg U G)) := by sorry
