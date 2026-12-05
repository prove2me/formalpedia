-- Prove2me | Theorems.hex_1b.hex_e6.Thm_GlobalTheory_LowerBoundCompare_genSup_rescale
-- name    : GlobalTheory.LowerBoundCompare.genSup_rescale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:42:43.744143+00:00
-- url     : https://prove2.me/theorems/1be6ee6a-9920-504f-8628-e0cdc865fe74
-- title:
--   Lower Bound Compare: gen Sup rescale
-- statement:
--   The Lower Bound Compare construction uses the gen Sup rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L166-L173

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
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
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
variable {j : ℕ}

theorem GlobalTheory.LowerBoundCompare.genSup_rescale (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j)
    (ka : WeightFamilies.Wt D j) (a : T.Q.c.F) (f : T.R j) (Z : Comp (T.Q.Xo j) T.Q.c) (σ : T.Q.c.F →+* ℂ) :
    genSup hG (rescale fn a) yP ka f Z σ = ‖σ a‖ ^ ka.n * genSup hG fn yP ka f Z σ := by sorry
