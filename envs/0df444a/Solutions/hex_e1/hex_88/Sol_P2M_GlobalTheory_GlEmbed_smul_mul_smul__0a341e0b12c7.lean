-- Prove2me | solution 1 for P2M_GlobalTheory_GlEmbed_smul_mul_smul__0a341e0b12c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:01:49.043008+00:00
-- url     : https://prove2.me/submissions/297844e1-0a03-4507-886e-c4ea957c07cf

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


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
namespace GlobalTheory.GlEmbed
theorem _root_.solution (a b : A) (P Q : Matrix m m A) : (a • P) * (b • Q) = (a * b) • (P * Q) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
end GlobalTheory.GlEmbed
