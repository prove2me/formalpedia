-- Prove2me | Theorems.hex_3b.hex_f7.Thm_P2M_GlobalTheory_FrameNorm_UnitFr_lact_one__f6d724dbb7f2
-- name    : P2M_GlobalTheory_FrameNorm_UnitFr_lact_one__f6d724dbb7f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:55:00.267154+00:00
-- url     : https://prove2.me/theorems/3bf7e079-0c11-5024-8121-be04a445e659
-- title:
--   P2 M Global Theory Frame Norm Unit Fr lact one  f6d724dbb7f2: P2 M Global Theory Frame Norm Unit Fr lact one  f6d724dbb7f2
-- statement:
--   The P2 M Global Theory Frame Norm Unit Fr lact one  f6d724dbb7f2 construction uses the P2 M Global Theory Frame Norm Unit Fr lact one  f6d724dbb7f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsUnitGramFrameBorelChange.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsUnitGramFrameBorelChange.lean#L208-L211

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameNorm GlobalTheory.FrameNorm.UnitFr
open NumberField ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
variable {X}

theorem P2M_GlobalTheory_FrameNorm_UnitFr_lact_one__f6d724dbb7f2 {Ψ : Finset (E →+* ℂ)} (y : Frame Ψ r) : lact (1 : GL (Fin r) E) y = y := by sorry

alias «GlobalTheory».«FrameNorm».«UnitFr».«lact_one'» := P2M_GlobalTheory_FrameNorm_UnitFr_lact_one__f6d724dbb7f2
