-- Prove2me | solution 1 for GlobalTheory.CechInv.iSup_pairOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:16.854203+00:00
-- url     : https://prove2.me/submissions/5db98f77-6702-4554-aea3-aab60c7e46f4

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {J : Type}
namespace GlobalTheory.CechInv
theorem _root_.solution (V : J → A.left.Opens) (hV : ⨆ a, V a = ⊤) : ⨆ t, pairOpen V t = ⊤ := by
  have hm : ∀ y : A.left, ∃ a, y ∈ V a := fun y ↦
    TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ a, V a by rw [hV]; trivial)
  refine eq_top_iff.2 fun z _ ↦ TopologicalSpace.Opens.mem_iSup.2 ?_
  obtain ⟨a, ha⟩ := hm (μ[A].left z)
  obtain ⟨b, hb⟩ := hm ((fst A A).left z)
  obtain ⟨c, hc⟩ := hm ((snd A A).left z)
  exact ⟨(a, b, c), ⟨⟨ha, hb⟩, hc⟩⟩
end GlobalTheory.CechInv
