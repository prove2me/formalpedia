-- Prove2me | solution 1 for GlobalTheory.T.hecke_preserves_good_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:38.294938+00:00
-- url     : https://prove2.me/submissions/1f7f1788-e824-46fc-90a0-9a51a013a20f

import Mathlib
import Definitions.hex_ed.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPart
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_59.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPartStatement
import Theorems.hex_10.hex_de.Thm_GlobalTheory_HkGoodStable_hkF_mem_V0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), CommG D → ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b k P, HkIdx i k P → ∀ x ∈ V0 D.nexp i j b, D.nexp.hkF i j b k P x ∈ V0 D.nexp i j b := by
  first | exact @GlobalTheory.HkGoodStable.hkF_mem_V0 | exact GlobalTheory.HkGoodStable.hkF_mem_V0 | (intros; apply GlobalTheory.HkGoodStable.hkF_mem_V0 <;> assumption)
end _root_.GlobalTheory.T
