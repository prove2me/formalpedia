-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dilation_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:34.443262+00:00
-- url     : https://prove2.me/submissions/cc743f8d-a452-4154-8b6d-9b821450702c

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Theorems.hex_1d.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_mul_right_of_normalises
import Theorems.hex_9a.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_elements_exist_all
import Theorems.hex_60.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_mul_mult
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_0a.hex_92.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_conj_mem_level__8da72d5cf2f6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (a b : ((D.mem u).A.Fv v)ˣ)
    (c : (D.mem u).C.cls i) :
    (D.fm u).dil i v a ((D.fm u).dil i v b c) = (D.fm u).dil i v (b * a) c := by
  obtain ⟨ka, hka, δa, ha⟩ := diamond_elements_exist_all Tf i hi v a
  obtain ⟨kb, hkb, δb, hb⟩ := diamond_elements_exist_all Tf i hi v b
  have W := Tf.val i hi
  have h1 := W.dil v a ka hka ((D.fm u).dil i v b c) δa ha
  have h2 := W.dil v b kb hkb c δb hb
  have h3 := class_mul_right_of_normalises _ _ _ _ δa (fun κ hκ => diamond_conj_mem_level' _ _ _ ha ⟨κ, hκ⟩) h2
  have hab : ((kb * ka : ℤ) : (D.mem u).A.Fv v) = ((b * a : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v) := by
    rw [Int.cast_mul, hka, hkb, Units.val_mul]
  have h4 := W.dil v (b * a) (kb * ka) hab c (δb * δa) (is_diamond_mul_mult _ _ _ hb ha)
  have h5 : (Quotient.mk'' ((Tf.cls i hi).y c * δb * δa) : Cls (Tf.cls i hi).lev) =
      Quotient.mk'' ((Tf.cls i hi).y c * (δb * δa)) := by rw [mul_assoc]
  exact (Tf.cls i hi).y_bij.1 (h1.trans (h3.trans (h5.trans h4.symm)))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
