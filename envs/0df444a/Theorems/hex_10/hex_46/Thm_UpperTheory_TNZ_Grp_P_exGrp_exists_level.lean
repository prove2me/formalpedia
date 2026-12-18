-- Prove2me | Theorems.hex_10.hex_46.Thm_UpperTheory_TNZ_Grp_P_exGrp_exists_level
-- name    : UpperTheory.TNZ.Grp.P_exGrp.exists_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:11:22.759071+00:00
-- url     : https://prove2.me/theorems/10464824-4aaf-5420-864b-e96f45178839
-- title:
--   P ex Grp: exists level
-- statement:
--   The P ex Grp construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L17-L51

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_71.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PExGrp
import Theorems.hex_24.hex_c9.Thm_Formalism_L2_NG_exists_level
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_71.hex_d6.Thm_GlobalTheory_Ex_FibIso_exists_level
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_ExpCmp_exists_level
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_LN_PreUnique_exists_level
import Theorems.hex_dd.hex_f5.Thm_GlobalTheory_LevelPullIso_exists_level
import Theorems.hex_59.hex_a6.Thm_GlobalTheory_MemLoc_FrobLaws_exists_level
import Theorems.hex_67.hex_09.Thm_GlobalTheory_PrimeToNormalVanishing_exists_level
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_SS_MaxUnr_exists_level
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_cb.hex_8d.Thm_GlobalTheory_ThetaSysOfObj_exists_level
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_TripleTheta_exists_level
import Theorems.hex_48.hex_31.Thm_GlobalTheory_TwistChoice_exists_level
import Theorems.hex_16.hex_36.Thm_GlobalTheory_UT_PullDescent_exists_level
import Theorems.hex_63.hex_e3.Thm_GlobalTheory_UU_TwistNonvan_exists_level
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_ZH_LabelKernel_exists_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_exGrp

theorem UpperTheory.TNZ.Grp.P_exGrp.exists_level (μ : kˣ →* ℂˣ) (hμ : IsSmoothChar μ) :
    ∃ c : ℕ, ∀ u : 𝒪[k]ˣ, (u : 𝒪[k]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ c → res μ u = 1 := by sorry
