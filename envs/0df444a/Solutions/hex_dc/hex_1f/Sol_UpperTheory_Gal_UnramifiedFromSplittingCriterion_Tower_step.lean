-- Prove2me | solution 1 for UpperTheory.Gal.UnramifiedFromSplittingCriterion.Tower.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:01.813501+00:00
-- url     : https://prove2.me/submissions/e4d220c3-35fc-474a-b468-35b0eb460da6

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_Published_IsGoodCMCurve_numberField
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion
attribute [instance] Fld.field Fld.numberField Fld.isCM Fld.algE Fld.algΩ Fld.tower Fld.closure Fld.abelian
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
namespace Tower
theorem _root_.solution {S : Set (HeightOneSpectrum (𝓞 E))} {X Y : Fld E Ω} (h : Tower S X) (h' : Layer S X Y) : Tower S Y :=
  Relation.ReflTransGen.tail h h'
end Tower
end UpperTheory.Gal.UnramifiedFromSplittingCriterion
