-- Prove2me | solution 1 for GlobalTheory.TopStep.CongQ.div_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:03:25.805605+00:00
-- url     : https://prove2.me/submissions/d57a28cb-2b4d-4eac-b315-15da34378861

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
omit [StarRing E]
namespace GlobalTheory.TopStep
namespace CongQ
theorem _root_.solution {a b : E} (h : CongQ P a b) : IntAt P (a / (qOf P : E)) ↔ IntAt P (b / (qOf P : E)) := by
  constructor
  · intro ha
    have := intAt_sub ha h.2.2
    rwa [← sub_div, sub_sub_cancel] at this
  · intro hb
    have := h.2.2.add hb
    rwa [← add_div, sub_add_cancel] at this
end CongQ
end GlobalTheory.TopStep
