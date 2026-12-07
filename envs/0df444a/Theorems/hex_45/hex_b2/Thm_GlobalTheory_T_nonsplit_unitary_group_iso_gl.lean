-- Prove2me | Theorems.hex_45.hex_b2.Thm_GlobalTheory_T_nonsplit_unitary_group_iso_gl
-- name    : GlobalTheory.T.nonsplit_unitary_group_iso_gl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:09:23.339181+00:00
-- url     : https://prove2.me/theorems/45b2665f-fbed-5225-90ca-31f89ada517f
-- title:
--   T: nonsplit unitary group iso gl
-- statement:
--   The T construction uses the nonsplit unitary group iso gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonsplitUnitaryGroupIsoGlStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonsplitUnitaryGroupIsoGlStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnitaryGroupIsoGl
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_30.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnitaryGroupIsoGlStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.EulerTw
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonsplit_unitary_group_iso_gl : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (u : Pl E), ¬ IsSplitAt u → ∃ e : GlobalTheory.EulerTw.Gam E n u ≃ₜ* GLw n u, ∀ g, e g = GeneralLinearGroup.map (pLoc E u) g.1 := by sorry
