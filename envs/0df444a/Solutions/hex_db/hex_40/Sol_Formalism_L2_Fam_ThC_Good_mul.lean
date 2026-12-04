-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.Good.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:15:37.739177+00:00
-- url     : https://prove2.me/submissions/a3bd9102-8474-4bb5-93fa-b2bb32e18072

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Theorems.hex_5d.hex_4d.Thm_Formalism_L2_Fam_ThC_UTri_mul
import Theorems.hex_2b.hex_b9.Thm_Formalism_L2_Fam_ThC_lA_vec
import Theorems.hex_8b.hex_cb.Thm_Formalism_L2_Fam_ThC_mt_mul
import Theorems.hex_68.hex_3f.Thm_Formalism_L2_Fam_ThC_good_of
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e6.hex_45.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesDat A B ι)
variable {d}
namespace Formalism.L2.Fam.ThC
namespace Good
theorem _root_.solution {n n' : GA D B} (h : Good d n) (h' : Good d n') : (Good d (n * n') ∧ tM d (n * n') = tM d n * tM d n') ∧
    ∀ x, Perp d x → bV d (n * n') x = bV d n x + (tM d n).mulVec (bV d n' x) := by
  have key : ∀ x, Perp d x → (mt B (n * n')).mulVec (ratV x) =
      ratV x + (eA d).mulVec (bV d n x + (tM d n).mulVec (bV d n' x)) := fun x hx => by
    rw [mt_mul, ← Matrix.mulVec_mulVec, h'.2.2 x hx, Matrix.mulVec_add, h.2.2 x hx, Matrix.mulVec_mulVec, h.1,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc]
  refine ⟨good_of _ ?_ (h.2.1.mul h'.2.1) fun x hx => ⟨_, key x hx⟩, fun x hx => ?_⟩
  · rw [mt_mul, Matrix.mul_assoc, h'.1, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc]
  · rw [bV, key x hx, add_sub_cancel_left, lA_vec]
end Good
end Formalism.L2.Fam.ThC
