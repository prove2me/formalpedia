-- Prove2me | solution 1 for GlobalTheory.LeviFubini.IntPts.mem_intMat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:33.691561+00:00
-- url     : https://prove2.me/submissions/3ee2d364-c1d8-4f06-9377-d0c22cdc72e8

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviFubini GlobalTheory.LeviFubini.IntPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.LeviFubini.IntPts
theorem _root_.solution {a b : ℕ} (w : Pl E) (X : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E))) :
    X ∈ intMat a b w ↔ ∀ i j, Multiplicative.toAdd X i j ∈ Ov E w := by
  let S : Subgroup (Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E))) :=
    { carrier := {X | ∀ i j, Multiplicative.toAdd X i j ∈ Ov E w}
      mul_mem' := fun {x y} hx hy i j => by
        show (Multiplicative.toAdd x + Multiplicative.toAdd y) i j ∈ Ov E w
        exact Subring.add_mem _ (hx i j) (hy i j)
      one_mem' := fun i j => by
        show (0 : Matrix (Fin a) (Fin b) (w.adicCompletion E)) i j ∈ Ov E w
        exact Subring.zero_mem _
      inv_mem' := fun {x} hx i j => by
        show (-Multiplicative.toAdd x) i j ∈ Ov E w
        exact Subring.neg_mem _ (hx i j) }
  have hv : ∀ x : w.adicCompletion E, Valued.v x ≤ 1 ↔ x ∈ Ov E w := fun x =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).symm
  constructor
  · intro hX
    refine (Subgroup.closure_le S).2 ?_ hX
    intro Y hY i j
    exact (hv _).1 (hY i j)
  · intro hX
    exact Subgroup.subset_closure fun i j => (hv _).2 (hX i j)
end GlobalTheory.LeviFubini.IntPts
