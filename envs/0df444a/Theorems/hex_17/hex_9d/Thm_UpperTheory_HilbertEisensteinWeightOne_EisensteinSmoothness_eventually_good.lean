-- Prove2me | Theorems.hex_17.hex_9d.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_eventually_good
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.eventually_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:50:36.393581+00:00
-- url     : https://prove2.me/theorems/179d2af8-8fad-58a6-87eb-a18eb8225af0
-- title:
--   Eisenstein Smoothness: eventually good
-- statement:
--   The Eisenstein Smoothness construction uses the eventually good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LibSmoothDec.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LibSmoothDec.lean#L65-L81

import Definitions.hex_36.hex_76.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContDiffOnOfContDiffAtOne
import Definitions.hex_9e.hex_b5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibSmoothDec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_90.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBC_eventually_good
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap ContDiff Topology
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.eventually_good (_g : GA F 2) : ∀ᶠ x in 𝓝 (UpperTheory.V.TR.oneL F 2),
    x ∈ Metric.ball (UpperTheory.V.TR.oneL F 2) (1 / 4) ∧ invL x ∈ Metric.ball (UpperTheory.V.TR.oneL F 2) (1 / 4) ∧
      x ∈ UpperTheory.V.TR.invSet F 2 ∧ ∀ v, 0 < (Matrix.of x).det v := by sorry
