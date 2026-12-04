-- Prove2me | solution 1 for GlobalTheory.IndexAssembly.leafX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:55.485931+00:00
-- url     : https://prove2.me/submissions/6907be7b-5d82-4a86-974e-cb1b05c648fb

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Theorems.hex_67.hex_38.Thm_GlobalTheory_IndexAssembly_one_le_b
import Theorems.hex_e9.hex_6b.Thm_GlobalTheory_IndexAssembly_four_le_n
import Theorems.hex_2a.hex_ee.Thm_Formalism_L2_Indef_Tree_OnPage_one_le_b
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {T : Core D} {EX : ErrX D} {Tp : ParamsT D L Pm} {hK : DV.KapDef D} [StarRing (𝓞 D.host.E)]
  {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
  {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj S P c} {ι : Bs.J → ℕ}
namespace GlobalTheory.IndexAssembly
theorem _root_.solution (h : RunTie T EX Tp hK O ι) (hN : NumTie Tp hK O) (hR : SizeRows Tp hK) : LeafX O := by
  have r9 := hR.2.2.2.2.2.2.2.2.1
  have hx := L.sc.one_lt_alt
  have hb := one_le_b L
  have hX : 0 < L.sc.X' := Real.exp_pos _
  have hk : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (show 1 ≤ D.R.k by have := D.R.m_add_three_le_k; omega)
  have hn : (4 : ℝ) ≤ D.R.n := by exact_mod_cast four_le_n D
  constructor
  · unfold OnObj.xe
    rw [h.x_eq, h.eps_eq]
    have h0 : 0 ≤ L.sc.b' := by unfold Scale.b' Scale.a; positivity
    have h1 : L.sc.x * L.sc.b / L.sc.X' ≤ L.sc.b := (le_mul_of_one_le_left h0 hk).trans r9
    rw [div_le_iff₀ hX, mul_comm L.sc.b] at h1
    refine ((Real.log_le_iff_le_exp (by linarith)).2 (le_of_mul_le_mul_right h1 (by linarith))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [L.sc.eps_pos])
  · have h1 := L.thickDensity_le_one
    rw [L.typeDensity_eq_card_div, div_le_one (by linarith)] at h1
    rw [hN.2.1, h.f_eq]
    unfold Ranks.f
    push_cast
    linarith
end GlobalTheory.IndexAssembly
