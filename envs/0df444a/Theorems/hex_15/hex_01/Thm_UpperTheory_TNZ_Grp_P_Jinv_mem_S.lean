-- Prove2me | Theorems.hex_15.hex_01.Thm_UpperTheory_TNZ_Grp_P_Jinv_mem_S
-- name    : UpperTheory.TNZ.Grp.P_Jinv.mem_S
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:25:31.512692+00:00
-- url     : https://prove2.me/theorems/15017e60-c6f3-51c6-a524-f4f46640847a
-- title:
--   P Jinv: mem S
-- statement:
--   The P Jinv construction uses the mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJinv.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJinv.lean#L75-L76

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_5e.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJinv
import Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fe
import Theorems.hex_cf.hex_52.Thm_Formalism_L2_SG_Pf_LocVolPrim_fe
import Theorems.hex_b3.hex_68.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_RI_Hyp_fe
import Theorems.hex_d9.hex_df.Thm_PI_LevelKSplit_W_SemiG_Dat_fe
import Theorems.hex_44.hex_0c.Thm_PI_ScPiBuildW_Loc_LocFrame_fe
import Theorems.hex_2d.hex_df.Thm_PI_TrDualLocW_mem_S
import Theorems.hex_a0.hex_73.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_mem_S
import Theorems.hex_42.hex_48.Thm_PI_VolSemiDirect_W_PG_Dat_fe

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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.P_Jinv

theorem UpperTheory.TNZ.Grp.P_Jinv.mem_S (hU : CcUm G) (A : Matrix (Fin n) (Fin n) 𝒪[k]) :
    A ∈ S G hU ↔ ∀ i j, A i j ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ fe G i j := by sorry
