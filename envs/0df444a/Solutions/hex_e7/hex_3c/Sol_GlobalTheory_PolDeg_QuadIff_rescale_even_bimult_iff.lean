-- Prove2me | solution 1 for GlobalTheory.PolDeg.QuadIff.rescale_even_bimult_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:04:39.993405+00:00
-- url     : https://prove2.me/submissions/1a6f3182-091b-4b53-9e5e-65eb92506b5a

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_f1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescalePsiEvenTauBimultIff
import Theorems.hex_5e.hex_00.Thm_GlobalTheory_PolDeg_QuadIff_exists_good_pt
import Theorems.hex_03.hex_e8.Thm_GlobalTheory_PolDeg_QuadIff_even_iff
import Theorems.hex_2c.hex_a4.Thm_GlobalTheory_PolDeg_QuadIff_bimult_iff
import Theorems.hex_6b.hex_88.Thm_GlobalTheory_PolDeg_QuadIff_even_at
import Theorems.hex_bc.hex_d9.Thm_GlobalTheory_PolDeg_QuadIff_bimult_at
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TauValues_bimult_iff
import Theorems.hex_34.hex_38.Thm_GlobalTheory_TauValues_even_iff
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.QuadIff
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PolDeg.QuadIff
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (g : D.X → (FractionRing R)ˣ),
    (D.PsiEven → ((GlobalTheory.PolDeg.rescale D g).PsiEven ↔ ∀ a : D.X, g (-a) = g a)) ∧
    (D.TauBimult → ((GlobalTheory.PolDeg.rescale D g).TauBimult ↔
      (∀ a a' b : D.X, g (a + a' + b) * g a * g a' * g b = g (a + a') * g (a + b) * g (a' + b)))) := by
  intro R _ _ D g
  obtain ⟨z, J, hJ⟩ := exists_good_pt D
  refine ⟨fun h => ⟨fun H a => ?_, fun H => ?_⟩, fun h => ⟨fun H a a' b => ?_, fun H => ?_⟩⟩
  · exact (even_at D g h a hJ).1 ((even_iff (rescale D g)).1 H a z J hJ)
  · exact (even_iff (rescale D g)).2 fun χ _ _ hJ' => (even_at D g h χ hJ').2 (H χ)
  · exact (bimult_at D g h a a' b hJ).1 ((bimult_iff (rescale D g)).1 H a a' b z J hJ)
  · exact (bimult_iff (rescale D g)).2 fun a a' b _ _ hJ' => (bimult_at D g h a a' b hJ').2 (H a a' b)
end GlobalTheory.PolDeg.QuadIff
