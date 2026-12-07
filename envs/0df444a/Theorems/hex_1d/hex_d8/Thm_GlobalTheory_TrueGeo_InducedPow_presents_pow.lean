-- Prove2me | Theorems.hex_1d.hex_d8.Thm_GlobalTheory_TrueGeo_InducedPow_presents_pow
-- name    : GlobalTheory.TrueGeo.InducedPow.presents_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:42:05.073574+00:00
-- url     : https://prove2.me/theorems/1dd821bf-b694-59c7-9e1f-16742d8f919b
-- title:
--   Induced Pow: presents pow
-- statement:
--   The Induced Pow construction uses the presents pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InducedMetricPow.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InducedMetricPow.lean#L44-L67

import Mathlib
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedPow
variable {X Z : Scheme.{0}} (B : LB X) (j : Z ⟶ X) (m : ℕ)
variable [IsIntegral Z]

theorem GlobalTheory.TrueGeo.InducedPow.presents_pow (hB : B.IsLB) {Δ : CartierDiv Z} {r : (B.pull j).ι → Z.functionFieldˣ}
    (hr : Presents Δ (B.pull j) r) :
    Presents (m • Δ) ((lbPow B m).pull j) fun i => r (fun _ => i PUnit.unit PUnit.unit) ^ m := by sorry
