-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.card_fin_filter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:23.057804+00:00
-- url     : https://prove2.me/submissions/5afd1059-af53-4be7-9426-22040880bb03

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (q : ℕ → Prop) [DecidablePred q] (a b : ℕ) (hb : b ≤ N) (h : ∀ i < N, q i ↔ a ≤ i ∧ i < b) :
    (Finset.univ.filter fun i : Fin N => q i).card = b - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact (h k k.isLt).mp hk
  · intro hi; exact ⟨⟨i, by omega⟩, (h i (by omega)).mpr hi, rfl⟩
end GlobalTheory.HodgeDegPos
