-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.tensor_rep_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:31:56.742733+00:00
-- url     : https://prove2.me/submissions/ce99175f-d648-4f8e-9112-3de24d2a7611

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
import Theorems.hex_4f.hex_9f.Thm_GlobalTheory_HilbTensorRep_tensor_rep
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution : ∀ B : RowsAut, (∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v) ∧ IsIrredOn (UJset (B.I.ε v)) (B.σ v)) → B.σs 1 = 1 ∧ (∀ g h, B.σs (g * h) = B.σs g * B.σs h) ∧ (∀ g u, ‖B.σs g u‖ = ‖u‖) ∧ (∀ u, Continuous fun g => B.σs g u) ∧ ∀ S : Submodule ℂ B.Hs, IsClosed (S : Set B.Hs) → (∀ g, ∀ u ∈ S, B.σs g u ∈ S) → S = ⊥ ∨ S = ⊤ := by
  intro B hB
  obtain ⟨hi, hs, hd⟩ := B.tens_spec
  have hmem : ∀ v (g : Formalism.REAL.UJ (B.I.ε v)), uMat g ∈ UJset (B.I.ε v) := fun v g => g.2
  let π : ∀ v, Formalism.REAL.UJ (B.I.ε v) →* (B.H v →L[ℂ] B.H v) := fun v =>
    { toFun := fun g => B.σ v (uMat g)
      map_one' := (hB v).1.1.1
      map_mul' := fun g h => (hB v).1.1.2 _ (hmem v g) _ (hmem v h) }
  have hn : ∀ v g a, ‖π v g a‖ = ‖a‖ := fun v g a => (hB v).1.2.1 _ (hmem v g) a
  have hc : ∀ v a, Continuous fun g => π v g a := fun v a =>
    ((hB v).1.2.2 a).comp_continuous (Units.continuous_val.comp continuous_subtype_val)
      (hmem v)
  have hirr : ∀ v, ∀ S : Submodule ℂ (B.H v), IsClosed (S : Set (B.H v)) →
      (∀ g, ∀ a ∈ S, π v g a ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro v S hS hSinv
    refine (hB v).2 S hS fun m hm a ha => ?_
    have hm' : Matrix.conjTranspose m * Formalism.REAL.Jm (B.I.ε v) * m = Formalism.REAL.Jm (B.I.ε v) := hm
    have hl : (Formalism.REAL.Jm (B.I.ε v) * Matrix.conjTranspose m * Formalism.REAL.Jm (B.I.ε v)) * m = 1 := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (Matrix.conjTranspose m), hm', Formalism.REAL.Jm_mul_self]
    let u : (Matrix (Fin B.I.n) (Fin B.I.n) ℂ)ˣ :=
      ⟨m, Formalism.REAL.Jm (B.I.ε v) * Matrix.conjTranspose m * Formalism.REAL.Jm (B.I.ε v), mul_eq_one_comm.mp hl, hl⟩
    exact hSinv ⟨u, hm⟩ a ha
  exact tensor_rep (π := π) (σs := B.σs) (tens := B.tens) hi hd hs hn hc hirr
end GlobalTheory.HilbTensorRep
