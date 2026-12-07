-- Prove2me | solution 1 for GlobalTheory.GlEmbed.sec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:19:16.682075+00:00
-- url     : https://prove2.me/submissions/6202c66e-49e4-4513-b81a-bded69691dc7

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_53.hex_59.Thm_GlobalTheory_GlEmbed_sec_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A)
namespace GlobalTheory.GlEmbed
theorem _root_.solution (pr_sec : ∀ a, pr (sec a) = a) (sec_pr : ∀ x, sec (pr x) = e * x) (a b : k) :
    sec (a * b) = sec a * sec b := by
  calc sec (a * b) = sec (pr (sec a * sec b)) := by rw [map_mul pr, pr_sec, pr_sec]
    _ = e * (sec a * sec b) := sec_pr _
    _ = sec a * sec b := by rw [← mul_assoc, sec_eq e pr sec pr_sec sec_pr]
end GlobalTheory.GlEmbed
