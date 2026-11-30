-- Prove2me | solution 1 for SensitivityUnaryGainSemantics.guardCount_eq_occupied
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:05:56.745887+00:00
-- url     : https://prove2.me/submissions/33310876-4522-442b-b01f-3400ba37032b

import Definitions.hex_11.hex_cf.Def_Sensitivity214439_Phase0_Solutions_FiniteRanks
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityFiniteRanks
end SensitivityFiniteRanks
namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityOperativeHeads
end SensitivityOperativeHeads
namespace SensitivityOwnTargetBounds
end SensitivityOwnTargetBounds
namespace SensitivityProfile456
end SensitivityProfile456
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction
namespace SensitivitySocketEventSupport
end SensitivitySocketEventSupport
namespace SensitivityStrictGateStates
end SensitivityStrictGateStates
namespace SensitivityUnaryGainSemantics
end SensitivityUnaryGainSemantics


/-! The full ordinary/firm unary recipe, represented by actual finite heights. -/
open SensitivityUnaryGainSemantics
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityProfile456 SensitivityGuardEvents
open SensitivityFiniteRanks SensitivityStrictGateStates SensitivitySocketEventSupport
open SensitivityOperativeHeads SensitivityOwnTargetBounds
set_option autoImplicit false
variable {V S I Color : Type}


theorem lt_rank_iff {I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (t : ℕ) (x : I → Bool) : t < rankHeight row x ↔ passes row t x := by
  unfold rankHeight
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨r, _, h⟩
    split_ifs at h with ha
    · have htl : t < L := by have := r.isLt; omega
      obtain ⟨c, hc⟩ := ha
      exact ⟨⟨t, htl⟩, rfl, c, hnested c ⟨t, htl⟩ r x (Fin.le_def.2 (by simp; omega)) hc⟩
    · omega
  · rintro ⟨j, hj, ha⟩
    exact ⟨j, Finset.mem_univ _, by rw [if_pos ha]; omega⟩

theorem active_iff {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (t : ℕ) (x : ((V × S) × I) → Bool) (chk : Finset (V × S)) :
    guardActive row t x chk ↔ t < guardHeight row x chk := by
  unfold guardActive guardHeight
  rw [Finset.lt_sup_iff]
  exact exists_congr (fun s => and_congr_right (fun _ => (lt_rank_iff hnested t _).symm))

theorem _root_.solution {row : RowFamily I Color 12} (hnested : Nested row)
    (guards : GuardFamily V S) (v : V) (cutoff : Fin 12) (threshold : ℕ)
    (hthreshold : cutoff.val ≤ threshold) (x : ((V × S) × I) → Bool) :
    guardCount row guards v threshold x = SensitivityUnaryGainNumeric.count threshold
      (occupiedGuardHeights row guards v cutoff x)  := by
  have hlist : ∀ (l : List ℕ), SensitivityUnaryGainNumeric.count threshold l = l.countP (fun h => decide (threshold < h)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold SensitivityUnaryGainNumeric.count at ih ⊢
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
      unfold SensitivityUnaryGainNumeric.occupied
      by_cases h : threshold < a <;> simp [h] <;> omega
  rw [hlist]
  unfold occupiedGuardHeights guardCount
  rw [List.countP_map, List.countP_eq_length_filter]
  have : ((guards v).filter (guardActive row threshold x)) =
      ((guards v).filter (guardActive row cutoff.val x)).filter (fun c => threshold < guardHeight row x c) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro c _
    rw [active_iff hnested, active_iff hnested]
    omega
  rw [this]
  set F := (guards v).filter (guardActive row cutoff.val x)
  rw [Finset.card_def, Finset.filter_val]
  conv_lhs => rw [← Finset.coe_toList F]
  rw [Multiset.filter_coe, Multiset.coe_card]
  rfl


