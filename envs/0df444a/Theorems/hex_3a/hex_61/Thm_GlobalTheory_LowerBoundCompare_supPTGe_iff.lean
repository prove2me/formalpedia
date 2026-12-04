-- Prove2me | Theorems.hex_3a.hex_61.Thm_GlobalTheory_LowerBoundCompare_supPTGe_iff
-- name    : GlobalTheory.LowerBoundCompare.supPTGe_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:40:50.087152+00:00
-- url     : https://prove2.me/theorems/3a61e57e-62ea-5e3e-99a8-5a57e746e643
-- title:
--   Lower Bound Compare: sup PTGe iff
-- statement:
--   The Lower Bound Compare construction uses the sup PTGe iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L115-L122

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
variable (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j)
  (ka : WeightFamilies.Wt D j)

theorem GlobalTheory.LowerBoundCompare.supPTGe_iff : SupPTGe h j hG fn yP ka ↔ DensityWith h j hG fn yP ka (fun _ _ _ => True) := by sorry
