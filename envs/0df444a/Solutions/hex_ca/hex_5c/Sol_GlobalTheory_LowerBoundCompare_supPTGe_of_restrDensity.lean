-- Prove2me | solution 1 for GlobalTheory.LowerBoundCompare.supPTGe_of_restrDensity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:49.645783+00:00
-- url     : https://prove2.me/submissions/7c8eb701-0f6f-4a18-8c8f-188a556a15da

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_8a.hex_51.Thm_GlobalTheory_LowerBoundCompare_DensityWith_mono
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_LowerBoundCompare_restrDensity_iff
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_LowerBoundCompare_supPTGe_iff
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
theorem solution (H : RestrDensity h j hG fn yP ka) : SupPTGe h j hG fn yP ka := by
  exact (supPTGe_iff h j hG fn yP ka).2
    (DensityWith.mono h j hG fn yP ka (fun _ _ _ _ => trivial) ((restrDensity_iff h j hG fn yP ka).1 H))
