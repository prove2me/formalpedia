-- Prove2me | Theorems.hex_1e.hex_86.Thm_GlobalTheory_LowerBoundCompare_not_restrDensity_rescale
-- name    : GlobalTheory.LowerBoundCompare.not_restrDensity_rescale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:48:17.939779+00:00
-- url     : https://prove2.me/theorems/1e869d1a-af7f-56d4-970f-a7175d8d3458
-- title:
--   Lower Bound Compare: not restr Density rescale
-- statement:
--   The Lower Bound Compare construction uses the not restr Density rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L195-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L195-L213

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

theorem GlobalTheory.LowerBoundCompare.not_restrDensity_rescale (h : LawsCore T) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (ka : WeightFamilies.Wt D j) (hn : ka.n ≠ 0) (a : T.Q.c.F) (σ : T.Q.c.F →+* ℂ) (hσ : ‖σ a‖ < 1)
    (Z : Comp (T.Q.Xo j) T.Q.c)
    (hle : ∀ G : (recB h).Cusp j ka, genSup hG fn yP ka (G : T.R j) Z σ ≤ (recB h).supN j ka σ G)
    (F : (recB h).Cusp j ka) (hF : F ∈ (recB h).Mlat j ka) (hZ : evC hG Z (F : T.R j) ≠ 0) :
    ¬ RestrDensity h j hG (rescale fn a) yP ka := by sorry
