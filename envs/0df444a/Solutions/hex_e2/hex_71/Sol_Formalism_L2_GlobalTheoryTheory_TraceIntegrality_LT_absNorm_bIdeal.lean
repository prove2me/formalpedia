-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.absNorm_bIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:57.334179+00:00
-- url     : https://prove2.me/submissions/11bbbc38-34af-4f6a-b7e2-07a2a4205e51

import Definitions.hex_d4.hex_17.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTArith
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Theorems.hex_39.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_relIndex_bIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (q : ℕ) (L : Submodule (𝓞 E) S.V) (hL : LatT S q L) (hq : q ≠ 0)
    (z : S.V) (hz : TrDual S L z) :
    Ideal.absNorm (bIdeal S L z) ≤ q * (discr E).natAbs ∧ Ideal.absNorm (bIdeal S L z) ≠ 0 := by
  obtain ⟨h1, h2⟩ := relIndex_bIdeal S q L hL hq z hz
  have hd : Ideal.absNorm (differentIdeal ℤ (𝓞 E)) = (discr E).natAbs := absNorm_differentIdeal E (𝓞 E)
  have hd0 : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero E)
  have hmul := AddSubgroup.relIndex_mul_index (H := (bIdeal S L z).toAddSubgroup)
    (K := (differentIdeal ℤ (𝓞 E)).toAddSubgroup) (fun x hx ↦ hx.2)
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, hd] at hmul
  rw [← hmul]
  exact ⟨Nat.mul_le_mul_right _ h1, mul_ne_zero h2 hd0⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
