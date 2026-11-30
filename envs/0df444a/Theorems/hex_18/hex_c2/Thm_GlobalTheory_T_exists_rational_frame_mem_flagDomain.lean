-- Prove2me | Theorems.hex_18.hex_c2.Thm_GlobalTheory_T_exists_rational_frame_mem_flagDomain
-- name    : GlobalTheory.T.exists_rational_frame_mem_flagDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:31:49.221205+00:00
-- url     : https://prove2.me/theorems/18c21467-e5d3-5d6f-b6c1-083ab0c2d1bd
-- title:
--   T: exists rational frame mem flag Domain
-- statement:
--   The T construction uses the exists rational frame mem flag Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalFrameMemFlagDomainStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalFrameMemFlagDomainStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameMemFlagDomain
import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
import Definitions.hex_cd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameMemFlagDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rational_frame_mem_flagDomain : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r), ∃ u : Fin r → Fin r → E, GlobalTheory.OrthoFrame.frm X.Ψ u ∈ X.dom := by sorry
