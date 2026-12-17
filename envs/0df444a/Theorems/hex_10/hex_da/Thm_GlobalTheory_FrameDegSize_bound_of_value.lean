-- Prove2me | Theorems.hex_10.hex_da.Thm_GlobalTheory_FrameDegSize_bound_of_value
-- name    : GlobalTheory.FrameDegSize.bound_of_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:24.17127+00:00
-- url     : https://prove2.me/theorems/10da6ce9-9e98-5182-ab5d-abb10272016b
-- title:
--   Frame Deg Size: bound of value
-- statement:
--   The Frame Deg Size construction uses the bound of value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundOfValue.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundOfValue.lean#L11-L25

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Definitions.hex_47.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundOfValue
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions GlobalTheory.CovHt GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.FrameDegSize

theorem GlobalTheory.FrameDegSize.bound_of_value :
    (OnObj fun D O _ _ _ _ => ∀ (c : O.Y.Comp) (τ : D.what₂.Tau),
      haveI : NeZero D.host.d := ⟨D.host.hyp.2.1.ne_zero⟩
      GlobalTheory.ShFam.Pad.degFrame O.s O.Φ O.met.hm c τ =
        ((O.S.Dw.p : ℝ) - O.S.Dw.q) / 2 * (GlobalTheory.CM.logOm D.host.E (chiK D)).re) →
    OnObj fun D O _ _ _ _ => ∀ (c : O.Y.Comp) (τ : D.what₂.Tau),
      |GlobalTheory.ShFam.Pad.degFrame O.s O.Φ O.met.hm c τ| ≤ 7 * O.Y.N * (Real.log D.host.rdE + |dlogL D 1|) := by sorry
