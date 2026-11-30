-- Prove2me | Theorems.hex_24.hex_59.Thm_GlobalTheory_OrthoFrame_dom_nonempty
-- name    : GlobalTheory.OrthoFrame.dom_nonempty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:08:00.796132+00:00
-- url     : https://prove2.me/theorems/24597e70-3d6a-58d9-865c-902828e263e6
-- title:
--   Ortho Frame: dom nonempty
-- statement:
--   The Ortho Frame construction uses the dom nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalFrameMemFlagDomain.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalFrameMemFlagDomain.lean#L35-L46

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
import Definitions.hex_46.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameMemFlagDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.OrthoFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.OrthoFrame.dom_nonempty {r : ℕ} (X : Data E r) : X.dom.Nonempty := by sorry
