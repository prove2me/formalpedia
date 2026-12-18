-- Prove2me | Theorems.hex_3f.hex_f0.Thm_UpperTheory_TNZ_Grp_P_Jinv_inv_mem
-- name    : UpperTheory.TNZ.Grp.P_Jinv.inv_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:24:08.712588+00:00
-- url     : https://prove2.me/theorems/3ff071cd-b4ca-5efe-8ecb-10be8c6afabe
-- title:
--   P Jinv: inv mem
-- statement:
--   The P Jinv construction uses the inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJinv.lean#L78-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJinv.lean#L78-L99

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_5e.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJinv
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_fe.hex_c6.Thm_PI_ScRefExists_ApP_inv_mem
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem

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

theorem UpperTheory.TNZ.Grp.P_Jinv.inv_mem (hU : CcUm G) (h : GL (Fin n) 𝒪[k])
    (hh : (h : Matrix (Fin n) (Fin n) 𝒪[k]) ∈ S G hU) :
    ((h⁻¹ : GL (Fin n) 𝒪[k]) : Matrix (Fin n) (Fin n) 𝒪[k]) ∈ S G hU := by sorry
