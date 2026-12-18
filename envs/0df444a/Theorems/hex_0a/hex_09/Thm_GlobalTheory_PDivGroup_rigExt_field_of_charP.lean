-- Prove2me | Theorems.hex_0a.hex_09.Thm_GlobalTheory_PDivGroup_rigExt_field_of_charP
-- name    : GlobalTheory.PDivGroup.rigExt_field_of_charP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:08:38.048905+00:00
-- url     : https://prove2.me/theorems/0a0942e4-7931-5558-8cdf-852bd99b3fdc
-- title:
--   PDiv Group: rig Ext field of char P
-- statement:
--   The PDiv Group construction uses the rig Ext field of char P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerEqRangeOfRangeEqKer.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerEqRangeOfRangeEqKer.lean#L29-L48

import Mathlib
import Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulIdStatement
import Definitions.hex_53.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDualStatement
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRigOfOmegaLeRangeRigExtMapVerschiebungStatement
import Definitions.hex_d0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmegaStatement
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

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
open CategoryTheory TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv

theorem GlobalTheory.PDivGroup.rigExt_field_of_charP (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] (h : (p : K) = 0) (G : PDivGroup p K) :
    Module.Finite K G.RigExt ∧ Module.finrank K G.RigExt = G.height ∧
    Module.finrank K G.omega + Module.finrank K G.dual.omega = G.height ∧
    LinearMap.range (rigExtMap (verschiebung h G)) = LinearMap.range (frobTwist h G).rigOfOmega ∧
    LinearMap.ker (rigExtMap (relFrob h G)) = LinearMap.range (frobTwist h G).rigOfOmega ∧
    LinearMap.ker (rigExtMap (verschiebung h G)) = LinearMap.range (rigExtMap (relFrob h G)) ∧
    LinearMap.range (rigExtMap (relFrob h G)) = Submodule.span K (Set.range (absFrob h G).rig) := by sorry
