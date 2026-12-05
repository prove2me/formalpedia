-- Prove2me | Theorems.hex_11.hex_e4.Thm_GlobalTheory_LowerBoundCompare_lamInputs_iff
-- name    : GlobalTheory.LowerBoundCompare.lamInputs_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:41.566948+00:00
-- url     : https://prove2.me/theorems/11e41e53-bbfe-5cbc-80f0-f143dff2b75c
-- title:
--   Lower Bound Compare: lam Inputs iff
-- statement:
--   The Lower Bound Compare construction uses the lam Inputs iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L237-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L237-L244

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

theorem GlobalTheory.LowerBoundCompare.lamInputs_iff (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (large₂ : SizeData₂ D) (C A P : ℝ) (ka wL : WeightFamilies.Wt D j) {N : ℕ} (w : Fin (N + 1) → T.R j)
    (n : ℕ) (hka : wtZ (wtA ka) ka.n = n • wtZ (wtA wL) wL.n) :
    (LamInputs h j hG fn yP large₂ C A P wL w n ↔
      ProdInLat h j ka w n ∧ DensityWith h j hG fn yP ka (IsRestr hG) ∧ LamConst j large₂ C A ka P n wL.size) ∧
    (SupPTGe h j hG fn yP ka ↔ DensityWith h j hG fn yP ka (fun _ _ _ => True)) := by sorry
