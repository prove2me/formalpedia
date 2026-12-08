-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Shortening.PublicRelative.selectedFront_frames
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T18:26:51.503486+00:00
-- url     : https://prove2.me/submissions/4e271fb8-9bc0-4784-99f0-185223b0ce93

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set

/-- Each compact matrix region eventually avoids every nonidentity member of a level group. -/
theorem eventually_identity_on_compact {K : Set Mat} (hK : IsCompact K) :
    ∃ l, ∀ d ≥ l, ∀ u : gamma d, split u.val.val ∈ K → u.val = 1 := by
  classical
  let E := {u : Orderˣ | split u.val ∈ K ∧ u ≠ 1}
  have hf : E.Finite := (split_preimage_compact_finite hK).preimage Units.val_injective.injOn
    |>.subset (fun _ hx => hx.1)
  have h (u : E) : ∃ d, u.val ∉ gamma (d+1) := by
    by_contra! hn
    exact u.property.2 (eq_one_of_mem_all hn)
  choose d hd using h
  let := hf.fintype
  let l := (Finset.univ.image d).sup id + 1
  refine ⟨l,?_⟩
  intro n hn u hu
  by_contra hne
  let v : E := ⟨u.val,hu,hne⟩
  have hi : d v ≤ (Finset.univ.image d).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem d (Finset.mem_univ v))
  exact hd v (gamma_antitone (show d v + 1 ≤ n by dsimp [l] at hn; omega) u.2)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMoves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The distance between product points is invariant under the integral translation. -/
theorem translatePoint_isometry (s : I → gamma 1) : Isometry (translatePoint s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, host_dist_sq,host_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (dist_smul (gammaSL 1 (s i)) (x i) (y i)))

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScanSpec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

attribute [local instance] cableOrder

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_ofFn {n : Nat} (es : Fin n → Expr ι) :
    cost (List.ofFn es) = ∑ i, (es i).size := by
  simp [cost, List.map_ofFn, List.sum_ofFn]

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_sum (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length = f.fragment.gates.length + ∑ i, (es i).size := by
  rw [step_gate_count, Batch.cost_ofFn]

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

variable [Fintype Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*} [Fintype σ] {b w : ℕ}

private theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

private theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

private theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

private theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

private theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

private theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

variable [Fintype σ]

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {b k w : ℕ}

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedWordCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private theorem zero_value (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value, Bool.toNat_false, zero_mul, zero_add] using ih

private theorem eval_formula (w : ℕ) (op : Op) (x : Fin w ⊕ Fin w → Bool)
    (fits : op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) < 2^w) :
    value (fun j => (formula w op j).eval x) =
      op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  cases op with
  | add => exact addWord_value x a b fits
  | sub =>
    by_cases h : value (x ∘ Sum.inr) ≤ value (x ∘ Sum.inl)
    · simp only [Op.apply, formula, mux_eval, leExpr_eval, h, decide_true, ite_true]
      exact subWord_value x a b h
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, zero_value, Op.apply, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  | minimum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, min_eq_left h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, min_eq_right (le_of_not_ge h)]; rfl
  | maximum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, max_eq_right h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, max_eq_left (le_of_not_ge h)]; rfl

private theorem formula_size (w : ℕ) (op : Op) (j : Fin w) :
    (formula w op j).size ≤ 100 * (w + 1) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  have ha (i : Fin w) : (a i).size ≤ 1 := le_rfl
  have hb (i : Fin w) : (b i).size ≤ 1 := le_rfl
  have hsum := sumWord_size_le false a b 1 ha hb j
  have hsub := subWord_size_le a b 1 ha hb j
  cases op <;> simp only [formula, addWord, mux, StatementCircuit.Expr.size, leExpr_size] <;>
    dsimp [a,b] at hsum hsub <;> omega

namespace WidthExpr

variable {I : Type*}

variable [Fintype I]

/-- The evaluator implements natural-number arithmetic on every well-sized record. -/
theorem frame_value (w : ℕ) (e : WidthExpr I) (x : I × Fin w → Bool)
    (h : e.Fits w (fun i => value (fun j => x (i,j)))) :
    value (fun j => (e.frame w).eval x j) = e.eval (fun i => value (fun j => x (i,j))) := by
  induction e with
  | field i => simp [frame, eval]
  | const n =>
    change n < 2^w at h
    simp only [frame, Frame.step_eval, StatementCircuit.Expr.eval, eval]
    exact (ParseBatchCounts.value_encode (w := w) ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt h)
  | binary op a b ia ib =>
    obtain ⟨ha,hb,hop⟩ := h
    let z := (Crossing.parallelFrame (frame w a) (frame w b)).eval x
    have hleft : value (z ∘ Sum.inl) = a.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ia ha
    have hright : value (z ∘ Sum.inr) = b.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ib hb
    have hbound : op.apply (value (z ∘ Sum.inl)) (value (z ∘ Sum.inr)) < 2^w := by
      rwa [hleft,hright]
    simpa only [frame, Frame.step_eval, eval, ← hleft, ← hright] using eval_formula w op z hbound

/-- The size depends on the number of static arithmetic operations and word bits, regardless
of the widths that the public records represent. -/
theorem frame_size (w : ℕ) (e : WidthExpr I) :
    (e.frame w).size ≤ e.nodes * (100 * (w+1)^2) := by
  induction e with
  | field i => simp [frame]
  | const n =>
    have h := Frame.step_size_le (Frame.initial (id : I × Fin w → _))
      (fun j => StatementCircuit.Expr.const ((ParseBatchCounts.numberWords w).symm ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
      1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_fin, zero_add, mul_one] at h
    exact h.trans (by simp [nodes]; nlinarith)
  | binary op a b ia ib =>
    have h := Frame.step_size_le (Crossing.parallelFrame (frame w a) (frame w b)) (formula w op)
      (100*(w+1)) (formula_size w op)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    change ((Crossing.parallelFrame (a.frame w) (b.frame w)).step (formula w op)).size ≤ _
    apply h.trans
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ia ib) (by nlinarith)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

private theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Above zero rows the padded size is strictly less than twice the source plus query count. -/
theorem layout_size (U Q : Type*) [Fintype U] [Fintype Q] (h : 0 < Fintype.card U + Fintype.card Q) :
    2^(Nat.clog 2 (Fintype.card U + Fintype.card Q)) < 2*(Fintype.card U + Fintype.card Q) :=
  TeamSorting.padding_lt_twice h

private theorem zeroValue : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value, zeroValue w]

private theorem key_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    keyValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (ks u) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem key_query (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (q : Q) :
    keyValue (assignment e ks vs qs x) (e.symm (.inr (.inl q))) = wordValue x (qs q) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem value_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    weightValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (vs u) := by
  simp [weightValue, assignment, encode, wordValue]

private theorem value_other (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (o : Q ⊕ P) :
    weightValue (assignment e ks vs qs x) (e.symm (.inr o)) = 0 := by
  cases o <;> simp [weightValue, assignment, encode, StatementCircuit.Expr.eval, zeroValue]

variable [Fintype U] [Fintype Q] [Fintype P]

private theorem assignment_bucket (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (a : ℕ) :
    bucket (keyValue (assignment e ks vs qs x)) (weightValue (assignment e ks vs qs x)) a =
      ∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0 := by
  classical
  unfold bucket
  rw [← e.symm.sum_comp (fun i => if keyValue (assignment e ks vs qs x) i = a then
    weightValue (assignment e ks vs qs x) i else 0), Fintype.sum_sum_type]
  simp [key_source, value_source, value_other]

variable [Fintype σ]

/-- Every request reads exactly the sum of source rows at its key. -/
theorem queries_value (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool)
    (fits : ∀ a, (∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0) < 2^w) (q : Q) :
    value (fun j => (queries e ks vs qs).eval x (q,j)) =
      ∑ u, if wordValue x (ks u) = wordValue x (qs q) then wordValue x (vs u) else 0 := by
  let z := assignment e ks vs qs x
  have he : ((Frame.initial id).step (encode e ks vs qs)).eval x = z := by
    have hid : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval id x i
    funext p
    simp [z, assignment, hid]
  have hq : isQuery z (e.symm (.inr (.inl q))) = true := by simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval]
  have hz (l) (hl : isQuery z l = true) : weightValue z l = 0 := by
    obtain ⟨o,rfl⟩ := e.symm.surjective l
    rcases o with u | v
    · simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval] at hl
    · exact value_other _ _ _ _ _ v
  have hf a : bucket (keyValue z) (weightValue z) a < 2^w := (assignment_bucket _ _ _ _ _ _).trans_lt (fits a)
  simp only [queries, Frame.select_eval, Frame.subst_eval, he]
  rw [frame_value z hz hf _ hq, assignment_bucket, key_query]

omit [Fintype U] [Fintype P] in
/-- Charging at most D gates per raw address or payload bit preserves the near-linear gate count. -/
theorem queries_size (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ u j, (ks u j).size ≤ D) (hv : ∀ u j, (vs u j).size ≤ D)
    (hq : ∀ q j, (qs q j).size ≤ D) :
    (queries e ks vs qs).size ≤ 2^b * ((k+1+w)*D + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have hb (p : Raw b k w) : (encode e ks vs qs p).size ≤ D := by
    rcases he : e p.1 with u | q | pad <;> rcases hp : p.2 with i | tag | j <;>
      simp [encode, he, hp, StatementCircuit.Expr.size, hD, hk, hv, hq]
  have hs := Frame.step_size_le (Frame.initial (id : σ → σ)) (encode e ks vs qs) D hb
  simp only [Raw, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Frame.initial_size, zero_add] at hs
  simp only [queries, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add hs (frame_size b k w)).trans (by ring_nf; rfl)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

omit [Fintype Q] [Fintype P] [Fintype σ] in
private theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

variable (p : Pins U σ k w)

private theorem zeroValue : ∀ v, value (fun _ : Fin v => false) = 0
  | 0 => rfl
  | v+1 => by simp [value, zeroValue v]

private theorem weight_value (x : σ → Bool) (u : U) :
    wordValue x (weight p u) = if x (p.active u) then value (x ∘ p.width u) else 0 := by
  cases h : x (p.active u) <;> simp [weight,wordValue,StatementCircuit.Expr.eval,h,
    Function.comp_def,zeroValue]

variable [Fintype U] [Fintype A] [Fintype σ]

/-- The sorting width is logarithmic in the number of real rows and legal bins.
Only the linear prefactor depends directly on that row count. -/
theorem frame_size (code : A ↪ Fin (2^k)) :
    let n := Fintype.card U + Fintype.card A
    (frame p code).size ≤ 2*(n+1)*laneCost (Nat.clog 2 n) k w := by
  intro n
  have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have := layout_size U A (Nat.pos_of_ne_zero hn)
      change 2^(Nat.clog 2 n) < 2*n at this
      omega
  exact (queries_size (layout U A) (fun u j => .input (p.key u j)) (weight p)
    (fun a => fixed (code a)) 3 (by decide) (fun _ _ => by change 1 ≤ 3; decide)
    (fun _ _ => le_rfl) (fun _ _ => by change 1 ≤ 3; decide)).trans (Nat.mul_le_mul_right _ pad)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype A] [Fintype σ] in
private theorem bucket_eq (h : Represents p N bin slot code x) (t : ℕ) :
    (∑ u, if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
  classical
  let g (u : U) := if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0
  change ∑ u, g u = _
  rw [← Finset.sum_subset (s₁ := Finset.univ.map slot) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := g) (by
      intro u _ hu
      have hr : u ∉ Set.range slot := by simpa using hu
      simp [g, weight_value, h.absent u hr])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  cases hb : bin e with
  | none => simp [g,weight_value,h.active,hb]
  | some a =>
    have hk : wordValue x (fun j => .input (p.key (slot e) j)) = (code a).val := h.address e a hb
    simp [g,weight_value,h.active,hb,hk,h.width e a hb]

/-- Every output word equals the bin's integral population in the interval allocator.
The word-fit hypothesis only concerns legal bins. It permits unused numerical keys
and arbitrary stale data at every inactive slot. -/
theorem frame_count (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  let ks (u : U) (j : Fin k) : Expr σ := .input (p.key u j)
  have atCode (b : A) :
      (∑ u, if wordValue x (ks u) = (code b).val then wordValue x (weight p u) else 0) =
        SeedIntervals.count N bin b := by
    rw [SeedIntervals.count_eq_sum, bucket_eq p N bin slot code x h]
    apply Finset.sum_congr rfl
    intro e _
    cases he : bin e <;> simp [Fin.val_inj, code.injective.eq_iff]
  have hf (t : ℕ) : (∑ u, if wordValue x (ks u) = t then wordValue x (weight p u) else 0) < 2^w := by
    by_cases ht : ∃ b, (code b).val = t
    · obtain ⟨b,rfl⟩ := ht
      exact (atCode b).trans_lt (fits b)
    · rw [bucket_eq p N bin slot code x h]
      have hz (e : N.Edge) : (bin e).any (fun a => decide ((code a).val = t)) = false := by
        cases bin e with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun eq => ht ⟨a,eq⟩]
      simp [hz]
  rw [frame, queries_value _ _ _ _ _ hf, fixed_value]
  exact atCode a

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

private theorem storedSite_occupied (e : N.Edge) (side : Bool) :
    storedSite N site rows dummy (rows e) side = site (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg site (dst_slot N rows dummy e)
  · exact congrArg site (src_slot N rows dummy e)

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

variable [Fintype B]

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackHeckeLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

omit [Fintype I] in
/-- Sampling preserves the old charge mask, including frozen cables. -/
theorem sampledBin_mask (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : (sampledBin input charged speed code frame carry i s e).isSome = charged i e := by
  cases hc : charged i e <;> simp [sampledBin, hc]

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort ParseBatchLookup PackedHistogram
open VPVNP.VerifierNetwork (Frame)

variable {q l r w D : ℕ} {U σ : Type*} {B : Type}

/-- Rewiring a valid tile and relative field yields its numeric bin key. -/
theorem tilePins_address (active : U → σ) (tile : U → ProductSlots q l → σ)
    (rel : U → Fin r → σ) (width : U → Fin w → σ) (x : σ → Bool)
    (b : B ↪ Fin (2^r)) (u : U) (a : (Fin q → Deck l) × B)
    (ht : x ∘ tile u = productWires l a.1) (hb : x ∘ rel u = (numberWords r).symm (b a.2)) :
    value (x ∘ (tilePins active tile rel width).key u) = (tileBinCode q l b a).val := by
  have hp : x ∘ (tile u ∘ (keySlots q l).symm) = keyWord q l a.1 := by
    funext j
    exact congrFun ht ((keySlots q l).symm j)
  change value (x ∘ prepend _ _) = value (prepend _ _)
  rw [prepend_map,hp,hb]

variable [Fintype U] [Fintype B] [Fintype σ]
variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) (code : B ↪ Fin (2^r))

/-- Exact bin populations on all legal product-tile addresses of a sparse moved table. -/
theorem tileFrame_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (binWord : ∀ e a, bin e = some a → x ∘ rel (slot e) = (numberWords r).symm (code a.2))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (frame (tilePins active tile rel width) (tileBinCode q l code)).eval x (a,j)) =
      SeedIntervals.count N bin a :=
  frame_count _ _ _ _ _ _ ⟨enabled, empty, fun e a he =>
    tilePins_address _ _ _ _ _ _ _ _ (tileWord e a he) (binWord e a he), widthWord⟩ fits a

/-- Size on the actual cover: one marker per legal tile/bin pair. The key has
ninety bits per cover level per factor, plus the relative-bin ordinal. -/
theorem tileFrame_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (frame (tilePins active tile rel width) (tileBinCode q l code)).size ≤
      2*(n+1)*laneCost (Nat.clog 2 n) (r+q*(30*(l+1)*3)) w := by
  simpa only [Fintype.card_prod] using frame_size (tilePins active tile rel width) (tileBinCode q l code)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (flag : U → B → σ) (code : B ↪ Fin (2^r))

omit [Fintype U] [Fintype σ] in
private theorem digit_size (u : U) (j : Fin r) : (digit flag code u j).size ≤ 2*Fintype.card B+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    split <;> rfl

omit [Fintype U] [Fintype σ] in
private theorem digit_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (digit flag code u j).eval x = (numberWords r).symm (code b) j := by
  have single (c : B) :
      ((if (numberWords r).symm (code c) j then Expr.input (flag u c) else .const false).eval x = true) ↔
        (numberWords r).symm (code c) j = true ∧ c = b := by
    cases (numberWords r).symm (code c) j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [digit,Expr.eval_disjoin_true,single]

/-- The binary representation of a valid tag is the chosen numerical bin code. -/
theorem ordinals_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (ordinals flag code).eval x (u,j) = (numberWords r).symm (code b) j := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  rw [ordinals, Frame.step_eval, hid]
  exact digit_eval flag code x u b h j

/-- Binary tag computation is linear in row count, with a fixed finite-bin factor. -/
theorem ordinals_size : (ordinals flag code).size ≤ Fintype.card U*r*(2*Fintype.card B+1) := by
  simpa only [ordinals,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin] using
    Frame.step_size_le (Frame.initial (id : σ → σ))
      (fun uj : U × Fin r => digit flag code uj.1 uj.2) _ (fun uj => digit_size flag code uj.1 uj.2)

variable (active : U → σ) (tile : U → ProductSlots q l → σ) (width : U → Fin w → σ)

/-- Work is linear in public rows and legal tile-bin pairs times a polynomial
in sort depth and binary widths. The tag lookup never scans the tiles. -/
theorem fromRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (fromRows flag code active tile width).size ≤ Fintype.card U*r*(2*Fintype.card B+1) +
      2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w := by
  intro n
  rw [fromRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (ordinals_size flag code) (tileFrame_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The one-hot batch computes the population used by every direction pool. It
requires no tag, geometric or width field to be meaningful on inactive rows. -/
theorem fromRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (tag : ∀ e a, bin e = some a → ∀ c, x (flag (slot e) c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (fromRows flag code active tile width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [fromRows,Frame.subst_eval]
  refine tileFrame_count N bin slot (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u)
    (fun u j => Sum.inr (u,j)) (fun u => Sum.inl ∘ width u) code
    ((ordinals flag code).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using tileWord
  · intro e b hb
    funext j
    rw [Function.comp_apply, Frame.withInput_eval_inr, ordinals_eval flag code x (slot e) b.2 (tag e b hb)]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckInverseFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private theorem conjugate_poly : Poly conjugateCoords := by
  have neg {f : Input → ℕ} (hf : Poly f) : Poly (fun p => complement p.1 (f p)) := by
    have h := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _ |>.comp Poly.fst).pair hf)
    exact modularRemainder_poly.comp (h.pair Poly.fst)
  exact Poly.pair (by fun_prop) ((neg (by fun_prop)).pair
    ((neg (by fun_prop)).pair (neg (by fun_prop))))

private theorem complement_val {m : ℕ} [NeZero m] (v : ZMod m) :
    complement m v.val = (-v).val := by
  have hv := (ZMod.val_lt v).le
  have hd : (((m : ℤ) - (v.val : ℤ)).natAbs) = m-v.val := by
    rw [← Nat.cast_sub hv,Int.natAbs_natCast]
  rw [complement,hd,← ZMod.val_natCast,Nat.cast_sub hv,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]

private theorem conjugate_correct (l : ℕ) (x : Deck l) :
    conjugateCoords (⟨7^l,by positivity⟩,binaryCoords l (deckAddress l x).val) =
      binaryCoords l (deckAddress l x⁻¹).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  change conjugateCoords (_,binaryCoords l (reduce l v.val.val)) =
    binaryCoords l (reduce l (v.val⁻¹ : Orderˣ).val)
  rw [inverse_star v.val v.2.1]
  rcases v.val.val with ⟨s,i,j,k⟩
  simp [conjugateCoords,binaryCoords,reduce,QuaternionAlgebra.star_mk,complement_val]

/-- Modular conjugation computes the inverse deck address on the physical
coordinate bits with a polynomial number of gates in the cover depth. -/
theorem deckInverse_frames :
    ∃ C e : ℕ, ∀ l, ∃ f : Frame (Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires l x) = deckWires l x⁻¹ := by
  obtain ⟨p⟩ := conjugate_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let bound : TimeBound := 3*wt + .const C*TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := bound.growth
  refine ⟨D,z,?_⟩
  intro l
  let W := 40*(l+1)
  let pre := codeWord (7^l).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [bound,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : Input := (⟨7^l,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length l
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega)
      (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (conjugateCoords src)) (pick i) at heval
    rw [show conjugateCoords src = binaryCoords l (deckAddress l x⁻¹).val from conjugate_correct l x] at heval
    exact heval

/-- Inverting the key output by the score circuit and exposing all physical
posttranslation wires takes one modular conjugation per surface factor. -/
theorem inverseKey_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (Fin (keyWidth q l)) (ProductSlots q l),
      f.size ≤ 1+q*C*(l+1)^e ∧ ∀ h : Fin q → Deck l, f.eval (keyWord q l h) = productWires l h⁻¹ := by
  obtain ⟨C,e,hC⟩ := deckInverse_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨inv,hs,he⟩ := hC l
  let input (i : Fin q) := Frame.initial (fun b => keySlots q l (i,b))
  let each (i : Fin q) := inv.subst (input i)
  obtain ⟨all,ha,hev⟩ := Crossing.exists_parallelFrames each
  refine ⟨all.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hsize : all.size ≤ 1 + q*inv.size := by simpa [each,input] using ha
    exact hsize.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hs) 1)
  · intro h
    funext ⟨i,b⟩
    have hi : (input i).eval (keyWord q l h) = deckWires l (h i) := funext fun _ => by simp [input]
    rw [Frame.select_eval,hev,Frame.subst_eval,hi,he]
    rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort ParseBatchCounts
open VPVNP.VerifierNetwork (Frame)
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (row : U → Frame σ (ProductSlots q l ⊕ B))

private theorem classifiers_size : (classifiers row).size ≤ 1 + ∑ u, (row u).size := by
  simpa only [classifiers,Frame.select_size] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.1

private theorem classifiers_eval (x : σ → Bool) (u : U) (j : ProductSlots q l ⊕ B) :
    (classifiers row).eval x (u,j) = (row u).eval x j := by
  simpa only [classifiers, Frame.select_eval] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.2 x u j

variable (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Each row program's gate charge is counted once. There is no product
of row count with the number of absolute tiles. -/
theorem movedRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (movedRows row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  intro n
  rw [movedRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (classifiers_size row) (fromRows_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The wired batch returns the exact population of the network's moved
bin, using the one-row classifier equality only at live cable names. -/
theorem movedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → ∀ j, (row (slot e)).eval x (.inl j) = productWires l a.1 j)
    (tag : ∀ e a, bin e = some a → ∀ c, (row (slot e)).eval x (.inr c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (movedRows row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [movedRows, Frame.subst_eval]
  refine fromRows_count (fun u b => Sum.inr (u,Sum.inr b)) code (Sum.inl ∘ active)
    (fun u j => Sum.inr (u,Sum.inl j)) (fun u => Sum.inl ∘ width u) N bin slot
    ((classifiers row).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · intro e b hb
    funext j
    rw [Function.comp_apply,Frame.withInput_eval_inr,classifiers_eval,tileWord e b hb]
  · intro e b hb c
    rw [Frame.withInput_eval_inr,classifiers_eval,tag e b hb]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationNamed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {I A B C : Type} {U σ : Type*} {q l r w D : ℕ}

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)

/-- Injective recoding of an optional bin leaves its bit population unchanged. -/
theorem count_map (bin : N.Edge → Option A) (f : A ↪ C) (a : A) :
    SeedIntervals.count N (fun e => (bin e).map f) (f a) = SeedIntervals.count N bin a := by
  rw [SeedIntervals.count_eq_sum,SeedIntervals.count_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases he : bin e <;> simp [f.injective.eq_iff]

variable [Fintype U] [Fintype σ] [Fintype B] [Fintype I] [DecidableEq I]
    (enum : Fin q ≃ I) (row : U → Frame σ (ProductSlots q l ⊕ B))
    (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- The size bound counts the occupied or reserved rows plus all actual legal geometric bins. -/
theorem namedRows_size :
    let n := Fintype.card U + Fintype.card (I → Deck l)*Fintype.card B
    (namedRows enum row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  have card : Fintype.card (Fin q → Deck l) = Fintype.card (I → Deck l) := by
    simp only [Fintype.card_fun, Fintype.card_congr enum]
  simpa only [namedRows,Frame.select_size,card] using movedRows_size row code active width

variable (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)

/-- Use the one-hot classifier's full output equality at each active old edge.
The result is the literal `count` at the original geometric seed. -/
theorem namedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a → (row (slot e)).eval x =
      Sum.elim (productWires l (a.1 ∘ enum)) (fun b => decide (b = a.2)))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (I → Deck l) × B) :
    value (fun j => (namedRows enum row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  let f := (indexBins (l := l) (B := B) enum).toEmbedding
  let tags (e : N.Edge) := (bin e).map f
  have unmap (e : N.Edge) (b) (h : tags e = some b) : ∃ c, bin e = some c ∧ f c = b := by
    cases hc : bin e <;> simp_all [tags]
  have hcount (c) : SeedIntervals.count N tags (f c) = SeedIntervals.count N bin c := count_map N bin f c
  rw [← hcount]
  simp only [namedRows,Frame.select_eval]
  apply movedRows_count row code active width N tags slot x _ empty _ _ _ _ (f a)
  · intro e
    simpa only [tags,Option.isSome_map] using enabled e
  · intro e b he j
    obtain ⟨c,hc,rfl⟩ := unmap e b he
    rw [classifies e c hc]
    rfl
  · intro e b he c
    obtain ⟨b,hb,rfl⟩ := unmap e b he
    rw [classifies e b hb]
    simp [f,indexBins]
  · intro e b he
    obtain ⟨c,hc,_⟩ := unmap e b he
    exact widthWord e c hc
  · intro b
    obtain ⟨c,rfl⟩ := (indexBins enum).surjective b
    exact (hcount c).trans_lt (fits c)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- The sort, segmented additions and row masking take at most cubic work per padded lane. -/
theorem laneCost_le (b k w : ℕ) : laneCost b k w ≤ 200*(b+k+w+1)^3 := by
  unfold laneCost
  ring_nf
  omega

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

/-- For fixed motion costs, number of factors and relative bins, the exact batch cost is
linear in reserved descriptors plus tiles, times a polynomial in the logarithm of the
expanded bound and tile count. The expanded bound covers all rows and their word values. -/
theorem jointCost_polylog (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (q bins C e : ℕ) :
    ∃ A p : ℕ, ∀ (d l w rows S : ℕ), d ≤ l → rows ≤ S → w ≤ Nat.clog 2 (S+1) →
      let V := Fintype.card (I → Deck l)
      let v := rows + V*bins
      let r := Nat.clog 2 bins
      1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w) ≤
        (rows+V+1)*A*(Nat.clog 2 (S+V+2)+1)^p := by
  let r := Nat.clog 2 bins
  let K := Nat.clog 2 (bins+1) + r + 270*q + 4
  let A := 1 + C*3^e + r*(2*bins+1) + 400*(bins+1)*K^3
  refine ⟨A,max 3 e,?_⟩
  intro d l w rows S hd hrows hw V v
  let L := Nat.clog 2 (S+V+2)+1
  let N := rows+V+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have depth := depth_le_clog_tiles I l
  have hvol := Nat.clog_mono_right 2 (show V ≤ S+V+2 by omega)
  have hdep : l+1 ≤ 3*L := by change l ≤ Nat.clog 2 V + 2 at depth; dsimp [L]; omega
  have hword : w ≤ L := by
    exact hw.trans ((Nat.clog_mono_right 2 (by omega : S+1 ≤ S+V+2)).trans (Nat.le_succ _))
  have count : v ≤ (bins+1)*(S+V+2) := by dsimp [v]; nlinarith only [hrows]
  have sort : Nat.clog 2 v ≤ Nat.clog 2 (bins+1) + Nat.clog 2 (S+V+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact count.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have hkey : keyWidth q l ≤ 270*q*L := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = 90*q*(l+1) := by ring
      _ ≤ 90*q*(3*L) := Nat.mul_le_mul_left _ hdep
      _ = _ := by ring
  have words : Nat.clog 2 v+(r+keyWidth q l)+w+1 ≤ K*L := by
    have hs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
    have hr := Nat.le_mul_of_pos_right r hL
    have hx : Nat.clog 2 (S+V+2) ≤ L := Nat.le_succ _
    simp only [K,Nat.add_mul]
    omega
  have hc : laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤ 200*(K*L)^3 :=
    (laneCost_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left words _))
  have hpad : v+1 ≤ N*(bins+1) := by dsimp [N,v]; nlinarith
  have hrow : rows ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := Nat.le_add_left _ _
  have hbase : d+1 ≤ 3*L := (Nat.add_le_add_right hd 1).trans hdep
  have hE : L^e ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_right ..)
  have h3 : L^3 ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_left ..)
  have h1 : 1 ≤ L^(max 3 e) := Nat.one_le_pow _ _ hL
  have hrun : rows*(C*(d+1)^e) ≤ N*(C*3^e)*L^(max 3 e) := by
    calc
      _ ≤ N*(C*(3*L)^e) := Nat.mul_le_mul hrow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = N*(C*3^e)*L^e := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hE
  have htag : rows*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^(max 3 e) := by
    calc
      _ ≤ N*r*(2*bins+1) := by gcongr
      _ = N*(r*(2*bins+1))*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hsort : 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤
      N*(400*(bins+1)*K^3)*L^(max 3 e) := by
    calc
      _ ≤ 2*(N*(bins+1))*(200*(K*L)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpad) hc
      _ = N*(400*(bins+1)*K^3)*L^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hone : 1 ≤ N*L^(max 3 e) := by simpa only [one_mul] using Nat.mul_le_mul hn h1
  change 1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + _) ≤ N*A*L^(max 3 e)
  calc
    _ ≤ N*L^(max 3 e) + N*(C*3^e)*L^(max 3 e) +
        (N*(r*(2*bins+1))*L^(max 3 e) + N*(400*(bins+1)*K^3)*L^(max 3 e)) :=
      Nat.add_le_add (Nat.add_le_add hone hrun) (Nat.add_le_add htag hsort)
    _ = N*A*L^(max 3 e) := by dsimp only [A]; ring

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedChildren
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Such reindexing preserves all actual distances. -/
theorem levelCast_dist {d l : ℕ} (hd : d = l) (x y : SurfaceHost I d) :
    dist (levelCast hd x) (levelCast hd y) = dist x y := by cases hd; rfl

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem translate_comp (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a (translatePoint b x) = translatePoint (a*b) x := by
  ext1 i
  change gammaSL 1 (a i) • (gammaSL 1 (b i) • x i) = gammaSL 1 (a i * b i) • x i
  rw [map_mul,mul_smul]

omit [Fintype I] in
private theorem origin_normalize (x : HyperbolicHost I) : translatePoint (origin x) (normalize x) = x := by
  ext1 i
  change gammaSL 1 ((toTile x i)⁻¹) • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- A fixed low residue determines every integral displacement in any given finite
table, including simultaneous displacement in all product factors. -/
theorem exists_separating_level {T : Type*} [Finite T] (v : T → I → gamma 1) :
    ∃ k, ∀ t u, (∀ i, (v t i : Deck k) = (v u i : Deck k)) → v t = v u := by
  let matrix (z : (T × T) × I) : Mat := split ((v z.1.1 z.2)⁻¹ * v z.1.2 z.2).val.val
  obtain ⟨k,hk⟩ := eventually_identity_on_compact (Set.finite_range matrix).isCompact
  refine ⟨k,fun t u h => funext fun i => ?_⟩
  let w := (v t i)⁻¹ * v u i
  have hw : (w : Deck k) = 1 := by
    change (↑((v t i)⁻¹ * v u i) : Deck k) = 1
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h i,inv_mul_cancel]
  have hmem : w ∈ (gamma k).subgroupOf (gamma 1) := (QuotientGroup.eq_one_iff w).mp hw
  have he := hk k le_rfl ⟨w.val,hmem⟩ (Set.mem_range_self (f := matrix) ((t,u),i))
  exact inv_mul_eq_one.mp (Subtype.ext he : w = 1)

omit [Fintype I] in
private theorem reduced_origin (d : ℕ) (x : HyperbolicHost I) :
    productAddress d (productProjection (d+1) x) = reduceMove d (origin x) := rfl

/-- A real shortest segment has the key read from its endpoints, for every low window. -/
theorem key_of_realizes {k d : ℕ} (hk : k ≤ d+1) {x y : SurfaceHost I (d+1)}
    {s : SegmentType I} (h : Realizes x y s.ends) : key k s = endpointKey hk x y := by
  rcases h with ⟨a,rfl,rfl,_⟩
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  funext i
  change (displacement s i : Deck k) = deckReduction hk (_⁻¹ * _)
  rw [productAddress_translate,productAddress_translate,reduced_origin,reduced_origin]
  simp only [Pi.mul_apply]
  rw [show ((reduceMove d a i * reduceMove d (origin s.ends.1) i)⁻¹ *
    (reduceMove d a i * reduceMove d (origin s.ends.2) i)) =
    (reduceMove d (origin s.ends.1) i)⁻¹ * reduceMove d (origin s.ends.2) i by group]
  change (↑((origin s.ends.1 i)⁻¹ * origin s.ends.2 i) : Deck k) =
    deckReduction hk ((↑(origin s.ends.1 i) : Deck (d+1))⁻¹ * ↑(origin s.ends.2 i))
  rw [map_mul,map_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rfl

/-- Segments with the same full normalized endpoint data differ only by one
integral translation. Their orientation and length agree. -/
private theorem congruent_ends {s t : SegmentType I}
    (hl : normalize s.ends.1 = normalize t.ends.1) (hr : normalize s.ends.2 = normalize t.ends.2)
    (hm : displacement s = displacement t) :
    let b := origin t.ends.1 * (origin s.ends.1)⁻¹
    translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2 := by
  let b := origin t.ends.1 * (origin s.ends.1)⁻¹
  change translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2
  have ends {x y : HyperbolicHost I} (hn : normalize x = normalize y)
      (ha : b * origin x = origin y) : translatePoint b x = y := by
    calc
      _ = translatePoint b (translatePoint (origin x) (normalize x)) := by rw [origin_normalize]
      _ = translatePoint (origin y) (normalize y) := by rw [translate_comp,ha,hn]
      _ = y := origin_normalize y
  refine ⟨ends hl (by simp [b,mul_assoc]),ends hr ?_⟩
  change origin t.ends.1 * (origin s.ends.1)⁻¹ * origin s.ends.2 = origin t.ends.2
  rw [mul_assoc,show (origin s.ends.1)⁻¹ * origin s.ends.2 = displacement t from hm]
  simp [displacement]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

private theorem lookup_correct_of_separates (k : ℕ)
    (hk : ∀ t u : B.types, (∀ i, (displacement t.val i : Deck k) = (displacement u.val i : Deck k)) →
      displacement t.val = displacement u.val) {d : ℕ} (hkd : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) (hne : x ≠ y) (hlen : dist x y ≤ 2*h) :
    ∃ t : B.types, lookup B k (endpointKey hkd x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨v,hv,hr⟩ := B.represents d x y hx hy hne hlen
  let t : B.types := ⟨v,hv⟩
  have kt : key k t.val = endpointKey hkd x y := key_of_realizes hkd hr
  have found : ∃ s : B.types, key k s.val = endpointKey hkd x y := ⟨t,kt⟩
  let s := found.choose
  have eq : key k s.val = key k t.val := found.choose_spec.trans kt.symm
  have hm := hk s t fun i => congrFun (congrArg (fun z => z.2.2) eq) i
  obtain ⟨hl,hd⟩ := congruent_ends (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq) hm
  let b := origin t.val.ends.1 * (origin s.val.ends.1)⁻¹
  obtain ⟨a,ha,he,hlen⟩ := hr
  refine ⟨s,by simp [lookup,found,s],a*b,?_,?_,?_⟩
  · rw [← translate_comp,hl]; exact ha
  · rw [← translate_comp,hd]; exact he
  · exact ((translatePoint_isometry b).dist_eq _ _).symm.trans (by rw [hl,hd]; exact hlen)

/-- The same distinguishing window recognizes coincident endpoints and recovers
joint lifts of all positive-length short cables. Identity is included as an extra
candidate in the finite separation argument, even for an empty segment catalog. -/
theorem exists_total_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1),
      (∀ x : SurfaceHost (Cube D) (d+1), lookup B k (endpointKey hk x x) = none) ∧
      ∀ x y : SurfaceHost (Cube D) (d+1), relative d x ∈ S → relative d y ∈ S →
        x ≠ y → dist x y ≤ 2*h → ∃ t : B.types,
        lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  let move : Option B.types → Cube D → gamma 1 := fun t => t.elim 1 fun u => displacement u.val
  obtain ⟨k,sep⟩ := exists_separating_level move
  refine ⟨k,fun {d} hk => ⟨?_,lookup_correct_of_separates B k (fun t u => sep (some t) (some u)) hk⟩⟩
  intro x
  have empty : ¬ ∃ s : B.types, key k s.val = endpointKey hk x x := by
    rintro ⟨s,he⟩
    have hn : normalize s.val.ends.1 = normalize s.val.ends.2 :=
      (congrArg Prod.fst he).trans (congrArg (fun z => z.2.1) he).symm
    have hd : displacement s.val = 1 := sep (some s) none fun i => by
      simpa [move,key,endpointKey] using congrFun (congrArg (fun z => z.2.2) he) i
    have hi : origin s.val.ends.1 = origin s.val.ends.2 := inv_mul_eq_one.mp hd
    have hab : s.val.ends.1 = s.val.ends.2 := by
      calc
        _ = translatePoint (origin s.val.ends.1) (normalize s.val.ends.1) := (origin_normalize _).symm
        _ = translatePoint (origin s.val.ends.2) (normalize s.val.ends.2) := by rw [hi,hn]
        _ = _ := origin_normalize _
    have hz := s.val.dist_ends
    rw [hab,dist_self] at hz
    linarith [s.val.positive]
  simp [lookup,empty]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog AddressCircuit StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- A depth-polynomial row circuit reads an arbitrary fixed finite table on
the ordered site tags and their relative low deck displacement. -/
theorem pairLookup_frames {Site I Out : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype I] [Fintype Out] (k : ℕ) :
    ∃ C e, ∀ l (hk : k ≤ l) (read : Site → Site → (I → Deck k) → Out → Bool),
      ∃ f : Frame (Bool × FieldBit Site I l) Out, f.size ≤ C*(l+1)^e ∧ ∀ a b x y,
        f.eval (pairInput l a b x y) = read a b fun i => deckReduction hk ((x i)⁻¹ * y i) := by
  let q := Fintype.card (Bool × I)
  let enum : Fin q ≃ Bool × I := (Fintype.equivFin _).symm
  obtain ⟨P,e,hP⟩ := productMetadataFrames (T := Site × Site) (I := Out) q k
  refine ⟨3*Fintype.card (Site × Site)+P,e,?_⟩
  intro l hk read
  let table (v : Site × Site) (s : Fin q → Deck k) :=
    read v.1 v.2 fun i => (s (enum.symm (true,i)))⁻¹ * s (enum.symm (false,i))
  obtain ⟨get,hsize,heval⟩ := hP l hk table
  let tag : Frame (Bool × FieldBit Site I l) (Site × Site) :=
    (Frame.initial id).step (jointTag l)
  let addr : Frame (Bool × FieldBit Site I l) (Fin q × Slots (width l)) :=
    Frame.initial fun i => ((enum i.1).1,.inr ((enum i.1).2,i.2))
  let joint := Crossing.parallelFrame tag addr
  refine ⟨get.subst joint,?_,?_⟩
  · have ht := Frame.step_size_le (Frame.initial id) (jointTag (I := I) (Site := Site) l) 3 fun _ => le_rfl
    have hs : joint.size ≤ 3*Fintype.card (Site × Site) := by
      simpa [joint,tag,addr,mul_comm] using ht
    rw [Frame.subst_size]
    have one : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_le_add hs hsize).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (3*Fintype.card (Site × Site)) one) _)
  · intro a b x y
    let s (i : Fin q) := if (enum i).1 then x (enum i).2 else y (enum i).2
    have hj : joint.eval (pairInput l a b x y) = metadataInput l (a,b) s := by
      funext z
      cases z with
      | inl u =>
        simp [joint,tag,Frame.step_eval,jointTag,Expr.eval,pairInput,metadataInput,Prod.ext_iff]
      | inr u =>
        rw [show joint = Crossing.parallelFrame tag addr from rfl,Crossing.parallelFrame_eval_inr]
        change addr.eval (pairInput l a b x y) u = deckWires l (s u.1) u.2
        cases hc : (enum u.1).1 <;> simp [addr,pairInput,s,hc]
    funext j
    rw [Frame.subst_eval,hj,heval]
    simp [table,s]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- A shared depth-polynomial circuit reads both endpoint records, including
zero-length cables that must contribute zero to the population. -/
theorem totalTypeRow_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f, f.size ≤ C*(d+2)^e ∧ TypeRow B d f := by
  obtain ⟨k,valid⟩ := exists_total_lookup_level B
  obtain ⟨C,e,frames⟩ := pairLookup_frames (Site := ↥S) (I := Cube D) (Out := ↥B.types) k
  refine ⟨k,C,e,?_⟩
  intro d hk
  let read (a b : ↥S) (disp : Cube D → Deck k) (t : B.types) := decide (lookup B k (a.val,b.val,disp) = some t)
  obtain ⟨f,hs,hf⟩ := frames (d+1) hk read
  refine ⟨f,hs,?_,?_⟩
  · intro x hx
    rw [endpointBits,hf]
    funext u
    change decide (lookup B k (endpointKey hk x x) = some u) = false
    simp [(valid hk).1 x]
  intro x y hx hy hn hxy
  obtain ⟨t,ht,hr⟩ := (valid hk).2 x y hx hy hn hxy
  refine ⟨t,hr,?_⟩
  rw [endpointBits,hf]
  funext u
  change decide (lookup B k (endpointKey hk x y) = some u) = decide (u=t)
  simp [ht,eq_comm]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog Crossing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
variable (catalogued : ∀ i v, relative d (sites i v) ∈ S)

/-- Fitted placement may use the exact type chosen by the circuit on every cable
of every pack. The two endpoints have a common integral lift with unchanged length. -/
theorem labels_of_typeRow {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types}
    (row : TypeRow B d f)
    (positive : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (short : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) :
    ∃ L : Labels B input active sites, ∀ w : Active input active,
      f.eval (cableBits input sites catalogued w.1 w.2.val) = fun u => decide (u=L.kind w) := by
  have edge (w : Active input active) := row.2 _ _ (catalogued w.1 _) (catalogued w.1 _) (positive w) (short w)
  choose kind represented read using edge
  choose lift src dst len using represented
  exact ⟨⟨kind,lift,src,dst,fun w => (len w).symm.trans (kind w).val.dist_ends⟩,read⟩

private theorem enabledExpr_size {T X : Type*} [Fintype T] :
    (enabledExpr (T := T) (X := X)).size ≤ 2*Fintype.card T+3 := by
  let xs := Finset.univ.toList.map fun t : T => (Expr.input (.inr t) : Expr ((Unit ⊕ X) ⊕ T))
  have h := Expr.size_disjoin_le xs 1 fun z hz => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    rfl
  change 1+(Expr.disjoin xs).size+1 ≤ _
  dsimp [xs]
  simp [xs] at h
  omega

/-- Gate cost of the charge-and-presence computation. -/
theorem markRow_size {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    (markRow f).size ≤ f.size + 2*Fintype.card T+3 := by
  have h := Frame.step_size_le (Frame.initial id) (fun _ : Unit => enabledExpr (T := T) (X := X))
    _ (fun _ => enabledExpr_size)
  simpa [markRow, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- The forwarded type bits are exactly the outputs of the geometric reader. -/
theorem markRow_tag {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) (t : T) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inr t) = f.eval x t := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.withInput_eval_inr]

/-- The presence bit ignores zero-length or uncharged wires and accepts every
charged wire carrying a catalog tag. -/
theorem markRow_enabled {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inl ()) = true ↔ b = true ∧ ∃ t, f.eval x t = true := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.step_eval,enabledExpr,Expr.eval,
    Expr.eval_disjoin_true,Frame.withInput_eval_inl,Frame.withInput_eval_inr]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicMovedBin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing PackMotions Framed
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- At a physical old cable row, the source address comes directly from
the placed source site. The resulting output bits encode precisely the
actual sampled tag for that edge. -/
theorem activeMovedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (shift : Cube D → Deck (d+2*n)),
          ∃ a : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (p,word,shift) w.2.val = some a ∧
            f.eval (rowInput (L.kind w) (shift ∘ enum) (fun j => addressAt _ (by omega)
              ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j)))) = binWires B enum a := by
  obtain ⟨C,k,H⟩ := movedBin_frames B enum p word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w shift => ?_⟩
  refine ⟨sampleBin B (L.kind w) (L.lift w) p word shift,
    sampleBin_eq_tag B input active L.kind L.lift w (p,word,shift), ?_⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentJoin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Crossing Cover Epoch Catalog PackMotions PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BigOperators

variable {Data X T : Type*} [Fintype Data] [Fintype X] [Fintype T] {V E k w : ℕ}

/-- An endpoint-derived type and activity bit at every padded cable row. -/
theorem batch_frames (field : X → Data) (f : Frame (Bool × X) T) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data T V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card T+3)) ∧
      ∀ x, let y := (expand Data w fit).eval x
        (∀ j, g.eval x (.inl j) = y j) ∧ ∀ i j, g.eval x (.inr (i,j)) =
          (markRow f).eval (Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i)) j := by
  let grab (i : Fin E) : Unit ⊕ Bool × X → Expanded Data V E k w :=
    Sum.elim (fun _ => .inl i) (pairAt field i)
  let row (i : Fin E) := (markRow f).subst (Frame.initial (grab i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames row
  let all := (bank.select fun ij : Fin E × (Unit ⊕ T) => ⟨ij.1,ij.2⟩).withInput
  refine ⟨all.subst (expand Data w fit),?_,?_⟩
  · have hbank : bank.size ≤ 1 + E*(markRow f).size := by simpa [row] using hb
    have hjoin := PublicEndpoints.join_size (cables := E) Data w fit
    simp only [all, Frame.subst_size,Frame.withInput_size,Frame.select_size,expand,parallelFrame_size,
      Frame.initial_size,zero_add]
    exact Nat.add_le_add hjoin (hbank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (markRow_size f)) 1))
  · intro x y
    refine ⟨fun j => ?_,fun i j => ?_⟩
    · simp [all,y,Frame.subst_eval,Frame.withInput_eval_inl]
    · have hr : (Frame.initial (grab i)).eval y = Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i) := by
        funext z
        cases z <;> simp [grab,y,expand]
      simp only [Frame.subst_eval,all,Frame.withInput_eval_inr,Frame.select_eval,he,row,hr,y]

/-- Site-field and width values of the shared expansion. -/
theorem expand_join (fit : V ≤ 2^k) (x : Raw Data V E k w → Bool)
    (j : PublicEndpoints.Outputs Data V E k w) :
    (expand Data w fit).eval x (.inr j) = (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) j := by
  have hx : (Frame.initial (Sum.inr : PublicEndpoints.Inputs Data V E k w → Raw Data V E k w)).eval x =
      x ∘ Sum.inr := funext fun _ => by simp
  simp [expand,Frame.subst_eval,hx]

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable (pos : N.Site → SurfaceHost (Cube D) (d+1)) (valid : ∀ v, relative d (pos v) ∈ S)
variable (field : FieldBit (↥S) (Cube D) (d+1) → Data)
variable (x : Raw Data V E k w → Bool) (fit : V ≤ 2^k)
variable (names : PublicEndpoints.Represents N site rows dummy (x ∘ Sum.inr))
variable (payload : ∀ v j, x (.inr (.inl (site v,field j))) = siteBits (pos v) (valid v) j)

set_option maxHeartbeats 1000000

include names payload

/-- For a live cable, both looked-up endpoint records are exactly the canonical
geometry of its ordered ends, including their tie-resolved tile addresses. -/
theorem expanded_occupied (e : N.Edge) : (expand Data w fit).eval x ∘ pairAt field (rows e) =
    endpointBits (pos (N.src e)) (pos (N.dst e)) (valid _) (valid _) := by
  have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

/-- An unused cable has two reads of the same reserved site, independently
of the stored charge bit. The type reader therefore emits no segment there. -/
theorem expanded_unused (i : Fin E) (hi : i ∉ Set.range rows) :
    let v := dummy (Packing.Names.rowSlot i)
    (expand Data w fit).eval x ∘ pairAt field i = endpointBits (pos v) (pos v) (valid v) (valid v) := by
  have hj := PublicEndpoints.join_unused N site rows dummy fit names i hi
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D copies q V E k w d : ℕ} {Data : Type*} [Fintype Data]
variable {P : Type} {bits : P → ℕ} {K : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

set_option maxHeartbeats 1200000 in
/-- The circuit precedes the choice of physical inputs, layout, field coefficients,
charged subset, placement, and cable widths. The linear number of padded rows is
multiplied only by the per-row table cost and the shared join's polylog overhead. -/
theorem physical_batch (field : FieldBit (↥S) (Cube D) (d+1) → Data)
    {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types} (row : TypeRow B d f) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card B.types+3)) ∧
      ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
        (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
        (valid : ∀ i v, relative d (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
        (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
        (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
        PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
        (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
          siteBits (sites v.1 v.2) (valid _ _) j) →
        (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
        (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
          (sites i ((input i).layout.dst e)) ≤ 2*h) →
        let active := positiveMask input sites charged
        ∃ L : Labels B input active sites, PhysicalReads B enum (Nat.zero_lt_succ d) field input active sites L rows
          (g.eval x) := by
  obtain ⟨g,gs,read⟩ := batch_frames (w := w) (E := E) field f fit
  refine ⟨g,gs,?_⟩
  intro copies P bits K input sites valid charged site rows dummy x names payload mask short active
  let N := (parallelPacks input).layout
  let pos (v : N.Site) := sites v.1 v.2
  let hc (v : N.Site) := valid v.1 v.2
  let y := (expand Data w fit).eval x
  have hh := read x
  have occupied (e : N.Edge) : y ∘ pairAt field (rows e) = cableBits input sites valid e.1 e.2 :=
    expanded_occupied N site rows dummy pos hc field x fit names payload e
  have empty (i : Fin E) (hi : i ∉ Set.range rows) :
      y ∘ pairAt field i = endpointBits (pos (dummy (Names.rowSlot i))) (pos (dummy (Names.rowSlot i))) (hc _) (hc _) :=
    expanded_unused N site rows dummy pos hc field x fit names payload i hi
  have test (z : Active input active) := z.2.property
  simp only [active,positiveMask,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨L,tags⟩ := labels_of_typeRow B input active sites valid row (fun z => (test z).2)
    (fun z => short _ _ (test z).1)
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · intro e
    rw [hh.2,occupied e,mask e]
    apply Bool.eq_iff_iff.mpr
    rw [markRow_enabled]
    constructor
    · rintro ⟨ch,t,ht⟩
      have hn : sites e.1 ((input e.1).layout.src e.2) ≠ sites e.1 ((input e.1).layout.dst e.2) := by
        intro he
        have hz : f.eval (cableBits input sites valid e.1 e.2) = fun _ => false := by
          have zero (a b : SurfaceHost (Cube D) (d+1)) (ha : relative d a ∈ S) (hb : relative d b ∈ S)
              (eq : a=b) : f.eval (endpointBits a b ha hb) = fun _ => false := by
            subst b
            exact row.1 _ _
          exact zero _ _ _ _ he
        simp [hz] at ht
      simp [active,positiveMask,ch,hn]
    · intro ha
      let z : Active input active := ⟨e.1,e.2,ha⟩
      refine ⟨(test z).1,L.kind z,?_⟩
      exact (congrFun (tags z) (L.kind z)).trans (by simp)
  · intro u hu
    rw [hh.2,empty u hu]
    apply Bool.eq_false_iff.mpr
    intro hLive
    obtain ⟨_,t,ht⟩ := (markRow_enabled _ _ _).mp hLive
    simp [row.1] at ht
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
    have hw (j : Fin w) : g.eval x (widthPin (rows e) j) =
        (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) (.inl (.inr (rows e,.inl j))) :=
      (hh.1 _).trans (expand_join fit x _)
    exact (congrArg ParseBatchSort.value (funext hw)).trans hj.2.2
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext t
    exact ((hh.2 (rows e) (.inr t)).trans (markRow_tag f _ _ t)).trans
      ((congrFun (congrArg f.eval (occupied e)) t).trans (congrFun (tags z) t))
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext j
    exact (hh.1 _).trans (congrFun (occupied e) (true,.inr (enum j.1,j.2)))

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidateRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q d n w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {U σ : Type*} (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w)
    {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (i : Fin copies)
    (slot : (input i).layout.Edge ↪ U) (x : σ → Bool)

private theorem rowOperands_size [Fintype σ] (u : U) : (rowOperands B a u).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa [rowOperands] using h

private theorem rowOperands_eval [Fintype σ] {hd : 1 ≤ d}
    (reads : CandidateReads B enum a input active sites L i slot x hd) (e) (he : active i e) :
    (rowOperands B a (slot e)).eval x = rowInput (L.kind ⟨i,e,he⟩) ((1 : Cube D → Deck (d+2*n)) ∘ enum)
      (fun j => addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j))) := by
  funext v
  rcases v with v | (v | v)
  · simpa [rowOperands,rowInput] using congrFun (reads.kinds e he) v
  · simp only [rowOperands,Frame.select_eval,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
      Frame.withInput_eval_inr,Frame.step_eval,rowInput]
    rfl
  · simpa [rowOperands,rowInput] using congrFun (reads.sources e he) v

set_option maxHeartbeats 1500000 in
/-- One candidate histogram with its literal integral widths. The emitted circuit depends
only on the stable physical table dimensions and pin names. -/
theorem candidateRow_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^k) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := candidateTag B input active sites L i p word
          (∀ b, SeedIntervals.count (input i).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (input i).layout bin b := by
  obtain ⟨C,k,rows⟩ := PublicMovedBin.activeMovedBin_frames B enum p word
  refine ⟨2+C,k,?_⟩
  intro d hd w U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) := g.subst (rowOperands B a u)
  refine ⟨namedRows enum row (binCode B.Bin) a.live a.width, ?_, ?_⟩
  · have hsize := namedRows_size enum row (binCode B.Bin) a.live a.width
    have hrow (u : U) : (row u).size ≤ (2+C)*(d+1)^k := by
      have h1 : 1 ≤ (d+1)^k := Nat.one_le_pow _ _ (by omega)
      simp only [row, Frame.subst_size,Nat.add_mul]
      exact Nat.add_le_add ((rowOperands_size B a u).trans (Nat.le_mul_of_pos_right _ h1)) hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact hsize.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro copies P bits K input active sites L i slot x reads bin fits b
    have mask (e) : (bin e).isSome = active i e := sampledBin_mask _ _ _ _ _ _ _ _ _
    apply namedRows_count (input i).layout enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty _ _ fits b
    · intro e b hb
      have he : active i e := by rw [←mask e,hb]; rfl
      obtain ⟨z,hz,hval⟩ := sem input active sites L ⟨i,e,he⟩ 1
      have ez : z = b := Option.some.inj (hz.symm.trans hb)
      subst b
      funext j
      rw [show row (slot e) = g.subst (rowOperands B a (slot e)) from rfl,
        Frame.subst_eval,rowOperands_eval B enum a input active sites L i slot x reads e he,hval]
      cases j with
      | inl j => rfl
      | inr b =>
        by_cases h : b = z.2 <;> simp [PublicMovedBin.binWires,h]
    · intro e b hb
      apply reads.widths
      rw [←mask e,hb]
      rfl

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1500000 in
/-- All finite candidate arrays for one pack before posttranslation. The histogram at the
deck selector's product address is the actual count at the corresponding geometric seed. -/
theorem candidate_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w),
        (∀ T : ℕ, Fintype.card U ≤ T → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ (Fintype.card U+V+1)*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := fun j => candidateTag B input active sites L i (perm j) (word j)
          (∀ j b, SeedIntervals.count (input i).layout (bin j) b < 2^w) →
          ∀ j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin j) (g ∘ enum.symm,b) := by
  choose C e all using fun j => candidateRow_frames B enum (perm j) (word j)
  let c := Finset.univ.sup C
  let k := Finset.univ.sup e
  obtain ⟨A,p,hpoly⟩ := jointCost_polylog (Cube D) q (Fintype.card B.Bin) c k
  refine ⟨m*A+1,p,?_⟩
  intro d hd w U σ instU instσ a
  choose f size he using fun j => all j d hd w a
  obtain ⟨batch,hbatch,eval⟩ := exists_parallelFrames f
  let output (j : Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w) :
      Σ _ : Fin m, ((Cube D → Deck (d+2*n)) × B.Bin) × Fin w :=
    Sigma.mk j.1 ((j.2.2.1 ∘ enum.symm,j.2.1),j.2.2.2)
  refine ⟨batch.select output, ?_, ?_⟩
  · intro T hT hw V
    let R := Fintype.card U+V+1
    let W := (Nat.clog 2 (T+V+2)+1)^p
    have each (j : Fin m) : (f j).size ≤ R*A*W := by
      have row := size j
      have factor : C j*(d+1)^(e j) ≤ c*(d+1)^k :=
        Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
          (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j)))
      apply row.trans
      apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ factor) 1) _)
      exact hpoly d (d+2*n) w (Fintype.card U) T (by omega) hT hw
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    have hR : 1 ≤ R := Nat.le_add_left _ _
    have hW : 1 ≤ W := Nat.one_le_pow _ _ (Nat.le_add_left _ _)
    change batch.size ≤ R*(m*A+1)*W
    calc
      _ ≤ 1 + m*(R*A*W) := hbatch.trans (Nat.add_le_add_left sum 1)
      _ ≤ R*W + m*(R*A*W) := Nat.add_le_add_right (by simpa only [one_mul] using Nat.mul_le_mul hR hW) _
      _ = _ := by ring
  · intro copies P bits K input active sites L i slot x reads bin fits j b g
    simp only [Frame.select_eval,output,eval]
    exact he j input active sites L i slot x reads (fits j) (g ∘ enum.symm,b)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledCandidateTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

private theorem sum_batch_budget {K : ℕ} (r : Fin K → ℕ) (V A W : ℕ) :
    ∑ i, (r i+V+1)*A*W = ((∑ i, r i)+K*(V+1))*A*W := by
  simp only [←Finset.sum_mul,Nat.add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_add]

set_option maxHeartbeats 1000000 in
/-- Literal candidate populations in the input bank of the full deck selection sequence. -/
theorem packTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ)
      {U : Fin copies → Type*} [∀ i, Fintype (U i)] {σ : Type*} [Fintype σ]
      (a : ∀ i, CandidatePins (↥B.types) (U i) σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, (∀ i, Fintype.card (U i) ≤ T) → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + ((∑ i, Fintype.card (U i))+copies*(V+1))*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : ∀ i, (input i).layout.Edge ↪ U i) (x : σ → Bool),
          (∀ i, CandidateReads B enum (a i) input active sites L i (slot i) x hd) →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (i,j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,one⟩ := candidate_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd w copies U instU σ instσ a
  choose frame size he using fun i => one d hd w (a i)
  obtain ⟨all,hall,run⟩ := exists_parallelFrames frame
  refine ⟨all.select (fun z => ⟨z.1,z.2⟩), ?_, ?_⟩
  · intro T hT hw V
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i T (hT i) hw)
    rw [sum_batch_budget] at sum
    exact hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot x reads bin fits i j b g
    simp only [Frame.select_eval,run]
    exact he i input active sites L i (slot i) x (reads i) (fits i) j b g

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q V E k w copies l n d : ℕ} {Data M : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- Uniform public reader for raw named cables at any deep input level. -/
theorem reconstruct_frames :
    ∃ cut C e : ℕ, ∀ (l : ℕ) (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w : ℕ) (_ : V ≤ 2^k) (field : FieldBit (↥S) (Cube D) l → Data),
      ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
        g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
          (1+E*(C*(l+1)^e+2*Fintype.card B.types+3)) ∧ Reconstructs B enum hl field g := by
  obtain ⟨cut,C,e,rows⟩ := totalTypeRow_frames B
  refine ⟨cut,C,e,?_⟩
  intro l hl hc Data inst V E k w fit field
  cases l with
  | zero => omega
  | succ z =>
    obtain ⟨f,hf,row⟩ := rows z hc
    obtain ⟨g,gs,sem⟩ := physical_batch B enum (E := E) (w := w) field row fit
    refine ⟨g,gs.trans ?_,sem⟩
    gcongr

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

/-- One shared word-adder per source or destination pointer. The bound is
linear in the number of child cable records and quadratic in word width,
independently of the number of other site or cable bits. -/
theorem merge_frames (B : Type*) [Fintype B] (copies V E w : ℕ) :
    ∃ f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w),
      f.size ≤ 1 + copies*E*600*(w+1)^2 ∧ MergeRows f := by
  let Lane := Fin copies × Fin E × Bool
  let get (z : Lane) (j : Unit × Fin w) : Fin copies × Raw B V E w w :=
    (z.1,.inr (.inr (z.2.1,.inr (z.2.2,j.2))))
  let add (z : Lane) := ((plus (V*z.1.val)).frame w).subst (Frame.initial (get z))
  obtain ⟨bank,hs,he⟩ := exists_parallelFrames add
  let read (p : Raw B (copies*V) (copies*E) w w) : (Fin copies × Raw B V E w w) ⊕ (Σ _ : Lane, Fin w) :=
    match p with
    | .inl u => let r := finProdFinEquiv.symm u; .inl (r.1,.inl r.2)
    | .inr (.inl (u,j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inl (r.2,j)))
    | .inr (.inr (u,.inl j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inr (r.2,.inl j)))
    | .inr (.inr (u,.inr (side,j))) => let r := finProdFinEquiv.symm u; .inr ⟨(r.1,r.2,side),j⟩
  let f := bank.withInput.select read
  refine ⟨f,?_,⟨?_,?_,?_,?_⟩⟩
  · have bound (z : Lane) : (add z).size ≤ 3*(100*(w+1)^2) := by
      simpa only [add,Frame.subst_size,Frame.initial_size,zero_add,plus,WidthExpr.nodes] using (plus (V*z.1.val)).frame_size w
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
    simp only [Finset.sum_const,Finset.card_univ,Lane,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id] at h
    apply (show f.size = bank.size by simp [f]).le.trans
    apply hs.trans (Nat.add_le_add_left (h.trans_eq ?_) 1)
    ring
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r side ptr fits
    let z : Unit × Fin w → Bool := fun j => x (i,.inr (.inr (r,.inr (side,j.2))))
    have readWord : (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) =
        ((plus (V*i.val)).frame w).eval z := by
      funext j
      simp only [f,read,Frame.select_eval,unflat_flat,Frame.withInput_eval_inr,he,add,Frame.subst_eval]
      exact congrArg (fun y => ((plus (V*i.val)).frame w).eval y j) (funext fun k => Frame.initial_eval _ _ _)
    change value (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) = _
    rw [readWord]
    have hfit : (plus (V*i.val)).Fits w (fun t => value (fun j => z (t,j))) := by
      change ptr < 2^w ∧ V*i.val < 2^w ∧ ptr + V*i.val < 2^w
      omega
    exact (plus (V*i.val)).frame_value w z hfit

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

/-- The site behind a global hole is precisely the reserved site in its child. -/
theorem parallelDummy_slot {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (i : Fin copies) (r : Fin E) :
    parallelDummy dummy (rowSlot (flat i r)) = ⟨i,dummy i (rowSlot r)⟩ := by
  have h : slotNumber _ (rowSlot (flat i r)) = flat i r := (slotNumber _).apply_symm_apply _
  exact congrArg (fun z : Fin copies × Fin E => (⟨z.1,dummy z.1 (rowSlot z.2)⟩ : Σ i, X i))
    ((congrArg finProdFinEquiv.symm h).trans (unflat_flat i r))

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

private theorem stored_occupied {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (e : N.Edge) (side : Bool) : storedSite N s r pad (r e) side = s (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg s (dst_slot N r pad e)
  · exact congrArg s (src_slot N r pad e)

private theorem stored_unused {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (i : Fin E) (hi : i ∉ Set.range r) (side : Bool) : storedSite N s r pad i side = s (pad (rowSlot i)) := by
  cases side
  · exact congrArg s (unused_row N r pad i hi).2.1
  · exact congrArg s (unused_row N r pad i hi).1

/-- The parallel padded source or destination site is the child padded site at the exact global offset. -/
theorem storedSite_parallel (i : Fin copies) (r : Fin E) (side : Bool) :
    storedSite (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) (flat i r) side =
      flat i (storedSite (input i).layout (sites i) (rows i) (dummy i) r side) := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    change storedSite _ _ _ _ (parallelName rows ⟨i,u⟩) side = _
    refine (stored_occupied (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) ⟨i,u⟩ side).trans ?_
    refine Eq.trans ?_ (congrArg (flat i) (stored_occupied (input i).layout (sites i) (rows i) (dummy i) u side)).symm
    cases side <;> rfl
  · rw [stored_unused (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (flat i r) (fun hh => h ((parallelName_mem rows i r).mp hh)) side,
      stored_unused (input i).layout (sites i) (rows i) (dummy i) r h side,
      parallelDummy_slot]
    rfl

/-- Width at every global row, including a hole, is exactly the child row's width. -/
theorem storedWidth_parallel (i : Fin copies) (r : Fin E) :
    storedWidth (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r) =
      storedWidth (input i).layout (rows i) (dummy i) r := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    exact (width_slot (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) ⟨i,u⟩).trans
      (width_slot (input i).layout (rows i) (dummy i) u).symm
  · exact (unused_row (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r)
      (fun hh => h ((parallelName_mem rows i r).mp hh))).2.2.trans ((unused_row (input i).layout (rows i) (dummy i) r h).2.2.symm)

/-- The global public arrays preserve the complete actual parallel layout,
all opaque payload fields, live masks, false hole masks and local geometric
catalogs. The only width condition concerns the size of the combined site IDs. -/
theorem merge_ready {S : Finset (HyperbolicHost (Cube D))}
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (hchild : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (merge : MergeRows f) :
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => pos v.1 v.2) field (fun c => mask c.1 c.2) (f.eval fun z => x z.1 z.2) := by
  let z : Fin copies × Raw B V E w w → Bool := fun t => x t.1 t.2
  refine ⟨fun v => (hchild v.1).valid v.2,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j side
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change address ((f.eval z) ∘ Sum.inr) (flat i r) side = _
    let v := storedSite (input i).layout (sites i) (rows i) (dummy i) r side
    have hloc : address (fun b => z (i,.inr b)) r side = v.val := (hchild i).names.addresses r side
    have hbound : v.val + V*i.val < 2^w := (flat i v).isLt.trans_le fit
    refine (merge.address z i r side (hloc ▸ hbound)).trans ?_
    rw [hloc]
    exact (congrArg Fin.val (storedSite_parallel input sites rows dummy i r side)).symm
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change value (fun b => f.eval z (.inr (.inr (flat i r,.inl b)))) = _
    simp only [merge.width,z]
    exact ((hchild i).names.widths r).trans (storedWidth_parallel input rows dummy i r).symm
  · rintro ⟨i,v⟩ j
    exact (merge.site z i (sites i v) (field j)).trans ((hchild i).payload v j)
  · rintro ⟨i,e⟩
    exact (merge.mask z i (rows i e)).trans ((hchild i).charge e)
  · intro j hj
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (merge.mask z i r).trans ((hchild i).hole r (fun hh => hj ((parallelName_mem rows i r).mpr hh)))

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open scoped Classical

variable {D q V E k w copies n d : ℕ} {Data : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) (home : Fin E → Fin copies) (i : Fin copies)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (owner : ∀ e, home (rows e) = e.1)

/-- Every unused name in a pack's row fiber is also unused in the full physical table. -/
theorem candidateSlot_absent (u : {v // home v=i}) (hu : u ∉ Set.range (candidateSlot home i input rows owner)) :
    u.val ∉ Set.range rows := by
  rintro ⟨⟨j,e⟩,eq⟩
  have hi : j=i := (owner ⟨j,e⟩).symm.trans ((congrArg home eq).trans u.property)
  subst j
  exact hu ⟨e,Subtype.ext eq⟩

variable (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites)

/-- The actual classifier and endpoint join feed every candidate of a pack
before the motion selection stage has produced any outputs. -/
theorem candidateReads_of_physical (y : Classified Data (↥B.types) V E k w → Bool) (hd : 1 ≤ d)
    (physical : PhysicalReads B enum (by omega) field input active sites L rows y) :
    CandidateReads B enum (candidatePins B enum home i field) input active sites L i
      (candidateSlot home i input rows owner) y hd :=
  ⟨fun e => physical.live ⟨i,e⟩, fun u hu => physical.empty u.val (candidateSlot_absent home i input rows owner u hu),
   fun e he => physical.widths ⟨i,e,he⟩, fun e he => physical.kinds ⟨i,e,he⟩,
   fun e he => physical.sources ⟨i,e,he⟩⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysicalTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions
open PublicPopulation ParseBatchSort Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

/-- The disjoint row fibers account for exactly the reserved cable names. -/
theorem candidateRows_card {E copies : ℕ} (home : Fin E → Fin copies) :
    ∑ i, Fintype.card {u // home u=i} = E := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv home)

set_option maxHeartbeats 1000000 in
/-- Every candidate in the selection table has the true width sum of its original pack.
The complete circuit precedes the physical labels and every execution of the selector. -/
theorem physicalPackTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) {Data : Type*} [Fintype Data]
      (V E k w copies : ℕ) (home : Fin E → Fin copies)
      (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      ∃ f : Frame (Classified Data (↥B.types) V E k w) (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, E ≤ T → w ≤ Nat.clog 2 (T+1) →
          let vol := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + (E+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
          (_ : ∀ e, home (rows e) = e.1) (x : Classified Data (↥B.types) V E k w → Bool),
          PhysicalReads B enum (by omega) field input active sites L rows x →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun s => f.eval x (i,j,b,g,s)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,frames⟩ := packTables_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd Data instData V E k w copies home field
  let pins := fun i => candidatePins B enum (V := V) (k := k) (w := w) home i field
  obtain ⟨f,size,sem⟩ := frames d hd w copies pins
  refine ⟨f,?_,?_⟩
  · intro T hT hw vol
    have hr (i : Fin copies) : Fintype.card {u // home u=i} ≤ T := by
      exact (Fintype.card_subtype_le _).trans (by simpa only [Fintype.card_fin] using hT)
    simpa only [candidateRows_card] using size T hr hw
  · intro P bits K input active sites L rows owner x physical bin fits
    exact sem input active sites L (fun i => candidateSlot home i input rows owner) x
      (fun i => candidateReads_of_physical B enum home i field input rows owner active sites L x hd physical) fits

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledPhysicalSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private theorem nativeVolume_nat (D l : ℕ) : nativeVolume D l = Nat.card (Cube D → Deck l) :=
  Nat.card_eq_fintype_card.symm

open scoped BorderVNP.Epoch.Cube

private theorem nativeVolume_eq (D l : ℕ) : nativeVolume D l = Fintype.card (Cube D → Deck l) :=
  (nativeVolume_nat D l).trans Nat.card_eq_fintype_card

private theorem count_le_total {D : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network D Port bits)
    {Bin : Type} (tag : N.Edge → Option Bin) (b : Bin) : SeedIntervals.count N tag b ≤ ∑ e, N.width e := by
  rw [SeedIntervals.count_eq_sum]
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The same physical candidate table works at every sufficiently wide word size. -/
theorem classifiedTablesAtWidth :
    ∃ A p : ℕ, ∀ (r l : ℕ) (hr : 1 ≤ r) (_ : l = r+2*n) (w copies : ℕ)
      {Data : Type*} [Fintype Data] (sites rows nameWidth : ℕ) (home : Fin rows → Fin copies)
      (field : FieldBit (↥S) (Cube D) (l+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck l)
      ∃ f : Frame (Classified Data (↥B.types) sites rows nameWidth w) (PackTables B.Bin q l m w copies),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ 1+(rows+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (points : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (l+2*n))
          (L : Labels B input active points) (slot : (parallelPacks input).layout.Edge ↪ Fin rows)
          (_ : ∀ a, home (slot a) = a.1) (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
          PhysicalReads B enum (by omega) field input active points L slot x →
          ∀ H : ℕ, H < 2^w → (∀ i, (∑ a, (input i).layout.width a) ≤ H) →
          tableCount (f.eval x) = B.deckCounts input active L.kind L.lift enum index ∧
            ∀ i j b g, B.deckCounts (d := l) input active L.kind L.lift enum index i j b g ≤ H := by
  obtain ⟨A,p,tables⟩ := physicalPackTables_frames B enum (fun i => (index i).1) (fun i => (index i).2)
  refine ⟨A,p,?_⟩
  intro r l hr hl w copies Data instData sites rows nameWidth home field
  subst l
  intro vol
  obtain ⟨table,hs,he⟩ := tables r hr sites rows nameWidth w copies home field
  refine ⟨table,?_,?_⟩
  · intro T hrows hbits
    have h₁ : table.size ≤ 1+(rows+copies*(nativeVolume D (r+2*n)+1))*A*
        (Nat.clog 2 (T+nativeVolume D (r+2*n)+2)+1)^p := hs T hrows hbits
    rwa [nativeVolume_eq] at h₁
  · intro Port bits K input active points L slot own x reads H hH htotal
    have cap i j b : SeedIntervals.count (input i).layout
        (candidateTag B input active points L i (index j).1 (index j).2) b ≤ H :=
      (count_le_total (input i).layout _ _).trans (htotal i)
    constructor
    · funext i j b g
      exact he input active points L slot own x reads (fun i j b => (cap i j b).trans_lt hH) i j b g
    · intro i j b g
      exact cap i j (g ∘ enum.symm,b)

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseSiteReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The serialized predecessor table supplies the two raw-site obligations
of both the dense site mover and the classifier, even when the physical
depth and the circuit depth are expressed differently. -/
theorem SegmentReady.fields_atLevel {D V E w lev z : ℕ} {S : Finset (HyperbolicHost (Cube D))}
    {Data P : Type*} {bits : P → ℕ} {N : Network D P bits} {site : N.Site ↪ Fin V} {row : N.Edge ↪ Fin E}
    {dummy : Fin E → N.Site} {pos : N.Site → SurfaceHost (Cube D) (lev+1)}
    {field : FieldBit (↥S) (Cube D) (lev+1) → Data} {mask : N.Edge → Bool} {x : Raw Data V E w w → Bool}
    (ready : SegmentReady S N site row dummy pos field mask x) (level : lev+1=z) :
    ∃ valid : ∀ v, relativeAt z (by omega) (levelCast level (pos v)) ∈ S,
      ∀ v j, x (.inr (.inl (site v,fieldAtLevel level field j))) =
        siteAtBits (by omega) (levelCast level (pos v)) (valid v) j := by
  cases level
  exact ⟨ready.valid,ready.payload⟩

variable {D n t m q copies d lev V E k w seeds : ℕ} [NeZero D]
    {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n)) (s : Stage t B.Bin lev child)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)
    (sitesMem : ∀ i v, relative (lev+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- The merged table uses no extra gates for the presence column. -/
theorem occupiedMerge_size
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    (occupiedMerge merge).size = merge.size := by
  simp [occupiedMerge]

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

/-- The merged segment table is precisely the ordinary merger applied to the child tables. -/
theorem occupiedMerge_raw :
    (occupiedMerge merge).eval x ∘ Sum.inr = merge.eval (fun z => x (z.1,.inr z.2)) := by
  funext j
  simp only [Function.comp_apply,occupiedMerge,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval]
  apply congrArg (fun t => merge.eval t j)
  funext z
  exact Frame.initial_eval _ _ _

/-- Reading the presence column at a flat row reads the corresponding child bit. -/
theorem occupiedMerge_flag (i : Fin copies) (r : Fin E) :
    (occupiedMerge merge).eval x (.inl (flat i r)) = x (i,.inl r) := by
  simp only [occupiedMerge,Frame.select_eval,Sum.elim_inl,unflat_flat,Frame.withInput_eval_inl]

/-- The global presence bit holds exactly on the stable names of the parallel layout. -/
theorem occupiedMerge_occupied {Edge : Fin copies → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (present : ∀ i r, x (i,.inl r) = true ↔ r ∈ Set.range (rows i))
    (j : Fin (copies*E)) :
    (occupiedMerge merge).eval x (.inl j) = true ↔ j ∈ Set.range (parallelName rows) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,r) = flat i r from rfl,occupiedMerge_flag,present,parallelName_mem]

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicTraceMotion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Epoch PublicSegments Hecke PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Compile the forward translation bank for all packs, using exactly the
one-hot motion and pullback key emitted by the concentration trace. -/
theorem traceMotion_frames :
    ∃ C e : ℕ, ∀ {D q : ℕ} (enum : Fin q ≃ Cube D) (B : Type) [Fintype B]
      (l m w copies : ℕ),
      ∃ f : Frame (PackTracePins B q l m w copies) (Motion (Fin m) q l copies),
        f.size ≤ 1+copies*(1+q*C*(l+1)^e) ∧
        ∀ (x : PackTracePins B q l m w copies → Bool) (pick : Fin copies → Fin m)
          (pull : Fin copies → Fin q → Deck l),
          (∀ i j, x (.inr (i,.inl j)) = true ↔ j = pick i) →
          (∀ i j, x (.inr (i,.inr j)) = keyWord q l (pull i) j) →
          f.eval x = motionWires enum pick (fun i => (pull i ∘ enum.symm)⁻¹) := by
  obtain ⟨C,e,make⟩ := inverseKey_frames
  refine ⟨C,e,?_⟩
  intro D q enum B inst l m w copies
  let Src := PackTracePins B q l m w copies
  obtain ⟨inv,hs,he⟩ := make q l
  let pins (i : Fin copies) : Frame Src (Fin (keyWidth q l)) :=
    Frame.initial (fun j => .inr (i,.inr j))
  let each (i : Fin copies) := inv.subst (pins i)
  obtain ⟨all,hall,out⟩ := Crossing.exists_parallelFrames
    (out := fun _ : Fin copies => ProductSlots q l) each
  let route : Motion (Fin m) q l copies → Src ⊕ (Σ _ : Fin copies, ProductSlots q l)
    | (i,.inl j) => .inl (.inr (i,.inl j))
    | (i,.inr j) => .inr ⟨i,j⟩
  refine ⟨all.withInput.select route,?_,?_⟩
  · have hsum : all.size ≤ 1+copies*inv.size := by simpa [each,pins] using hall
    exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left copies hs) 1)
  · intro x pick pull flag key
    have hkey (i : Fin copies) : (pins i).eval x = keyWord q l (pull i) := by
      funext j; simpa only [pins,Frame.initial_eval] using key i j
    funext z
    rcases z with ⟨i,j|⟨c,j⟩⟩
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inl,motionWires,Sum.elim_inl]
      exact Bool.eq_iff_iff.mpr ((flag i j).trans decide_eq_true_iff.symm)
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inr,out,each,Frame.subst_eval,hkey,he,
        motionWires,Sum.elim_inr,productWires,Pi.inv_apply,Function.comp_apply,Equiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
/-- The selector indices and forward translations obtained from a physical
concentration witness coincide with the candidate and shifts consumed by
the canonical site pattern. -/
theorem deckSample_motionWires {D q l l' n m copies : ℕ} (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : l=l') (pick : Fin copies → Fin m) (pull : Fin copies → Fin q → Deck l) :
    let ω := fun i => deckSample enum index (pick i,pull i)
    motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j)) =
      motionWires enum pick (fun i j => deckCast level ((pull i ∘ enum.symm)⁻¹ j)) := by
  cases level
  dsimp only
  have h (i : Fin copies) : sampledChoice index (deckSample enum index (pick i,pull i)) = pick i :=
    index.symm_apply_apply (pick i)
  simp_rw [h]
  rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPackFrontWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X S R Y Z : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Y] [Fintype Z]

/-- The front-end gate list contains exactly one copy of each stage. -/
theorem frontWires_size (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    (frontWires merge classify motion).size = merge.size + (classify.size+motion.size) := by
  simp [frontWires]

/-- Saving rows and the independent occupied bits preserves every merged
field and feeds the literal classification to the literal motion selector. -/
theorem frontWires_eval (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z)
    (x : X → Bool) :
    let saved := merge.eval x
    let y := classify.eval (saved ∘ Sum.inr)
    (frontWires merge classify motion).eval x = Sum.elim saved (Sum.elim (motion.eval y) y) := by
  intro saved y
  let classRead := (classify.subst (Frame.initial (Sum.inr : R → S ⊕ R))).withInput
  have hread : (Frame.initial (Sum.inr : R → S ⊕ R)).eval saved = saved ∘ Sum.inr := funext fun _ => by simp
  have cls : classRead.eval saved = Sum.elim saved y := by
    funext v
    cases v <;> simp [classRead,y,hread]
  let moved := (motion.subst (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y))).withInput
  have hin : (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  have mo : moved.eval (Sum.elim saved y) = Sum.elim (Sum.elim saved y) (motion.eval y) := by
    funext v
    cases v <;> simp [moved,hin]
  funext v
  simp only [frontWires,Frame.subst_eval,Frame.select_eval]
  change moved.eval (classRead.eval saved)
    ((Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) v) = _
  rw [cls,mo]
  rcases v with v | (v|v) <;> rfl

variable {D n d k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type*}

private theorem cast_ne {I : Type} {a b : ℕ} (h : a=b) (x y : SurfaceHost I a) :
    levelCast h x ≠ levelCast h y ↔ x ≠ y := by cases h; rfl

/-- Classifying the positive part after reindexing the depth selects exactly
the positive-length charged cables of the physical child. -/
theorem positiveMask_childSites (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)) :
    positiveMask (fun i => (child i).pack) (childSites child) (fun i => (child i).charged) =
      fun i => (child i).active := by
  funext i a
  simp only [positiveMask,childSites,PlacedPack.active,cast_ne]

/-- Ownership of each occupied row is read from the corresponding physical
rectangle of the merged directory. -/
theorem parallelName_owner {k E : ℕ} {Edge : Fin k → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (a : Σ i, Edge i) : (finProdFinEquiv.symm (parallelName rows a)).1 = a.1 := by
  exact congrArg Prod.fst (unflat_flat a.1 (rows a.1 a.2))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPackFrontRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n d k V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {Data : Type*} [Fintype Data] {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))

/-- A segment reader applied to the saved parallel layout produces a single
set of labels for the actual positive child cables at the motion domain.
Transporting the level changes neither cable charge nor measured distance. -/
theorem frontChildRead (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V)
    (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    (raw : Raw Data (k*V) (k*E) w w → Bool)
    (ready : SegmentReady S (parallelPacks fun i => (child i).pack).layout (parallelName sites)
      (parallelName rows) (parallelDummy dummy) (fun v => (child v.1).site v.2) field
      (fun a => (child a.1).charged a.2) raw)
    (short : ∀ i a, (child i).charged a = true →
      dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h)
    (reader : Frame (Raw Data (k*V) (k*E) w w) (Classified Data (↥B.types) (k*V) (k*E) w w))
    (recovers : Reconstructs.{_,u} B (factorEnum D) (by omega)
      (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field) reader) :
    ∃ L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child),
      PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
        (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L (parallelName rows) (reader.eval raw) := by
  let level := Nat.add_right_comm d (2*n) 1
  obtain ⟨valid,fieldRead⟩ := ready.fields_atLevel level
  have hdist (i a) (ha : (child i).charged a = true) :
      dist (childSites child i ((child i).pack.layout.src a)) (childSites child i ((child i).pack.layout.dst a)) ≤ 2*h := by
    rw [childSites,childSites,levelCast_dist]
    exact short i a ha
  have out := recovers (fun i => (child i).pack) (childSites child) (fun i v => valid ⟨i,v⟩)
    (fun i => (child i).charged) (parallelName sites) (parallelName rows) (parallelDummy dummy)
    raw ready.names fieldRead ready.charge hdist
  rw [positiveMask_childSites child] at out
  exact out

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCalibratedPhysicalWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The actual cable histogram and the same selector that realizes the calibrated
constant compose with one tile-volume factor per child. The physical trace
decodes the bits of this composite on each admissible classified input. -/
theorem classifiedTraceAtWidth_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P A p C e : ℕ, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0 < d) (_ : 1 ≤ r) (_ : d+1 = r+2*n) (hk : 0 < k)
      {Data : Type*} [Fintype Data] (sites rows nameWidth H w : ℕ) (home : Fin rows → Fin k)
      (field : FieldBit (↥S) (Cube D) (d+1+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w →
      ∃ (table : Frame (Classified Data (↥B.types) sites rows nameWidth w) (B.SelectionTables n (d+1) w k))
        (selector : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k)),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          (selector.subst table).size ≤ 1+(rows+k*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p +
            (1+k*(vol*C*(d+1+w+1)^e))) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          ∀ (slot : (parallelPacks (fun i => (child i).pack)).layout.Edge ↪ Fin rows) (_ : ∀ a, home (slot a) = a.1)
            (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
            PhysicalReads B (factorEnum D) (by omega) field (fun i => (child i).pack) (fun i => (child i).active)
              (childSites child) L slot x →
            (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
            B.PhysicalTrace child L selector (table.eval x) hk N ∧
              (selector.subst table).eval x = selector.eval (table.eval x) := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B (factorEnum D) (candidateEnum D n)
  obtain ⟨P,C,e,hP,make⟩ := compiled
  refine ⟨P,A,p,C,e,hP,?_⟩
  intro d r k hd hr level hk Data instData sites rows nameWidth H w home field vol den hH width
  obtain ⟨table,hs,reads⟩ := tables r (d+1) hr level w k sites rows nameWidth home field
  obtain ⟨selector,ht,run⟩ := make d k w hd hk den
  refine ⟨table,selector,?_,?_⟩
  · intro T hrows hw
    rw [Frame.subst_size]
    exact Nat.add_le_add (hs T hrows hw) ht
  · intro Port bits K child L midpoint slot owner x input cap
    obtain ⟨hz,hcount⟩ := reads (fun i => (child i).pack) (fun i => (child i).active) (childSites child)
      L slot owner x input H hH cap
    exact ⟨run child L midpoint (table.eval x) H hz hcount width,funext (Frame.subst_eval selector table x)⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectedFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.Frame Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open Hecke PackMotions Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

private theorem forwardAt_size {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : (forwardAt level f).size = f.size := by cases level; rfl

private theorem forwardAt_eval {X M : Type*} [Fintype X] [Fintype M] [DecidableEq M]
    {q a b k : ℕ} (enum : Fin q ≃ Cube D) (level : a=b) (f : Frame X (Motion M q a k)) (x : X → Bool)
    (pick : Fin k → M) (shift : Fin k → Cube D → Deck a) (he : f.eval x = motionWires enum pick shift) :
    (forwardAt level f).eval x = motionWires enum pick (fun i j => deckCast level (shift i j)) := by
  cases level
  exact he

/-- A complete selected physical front end for a node of the public combining
tree. All cutoffs and cost coefficients precede the depth, fan-in, table shape
and valuation. Every real cable and the same selected geometric motion feed
both the successor site table and the cut-directory stage. -/
theorem selectedFront_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P cut : ℕ, ∃ cost : FrontCosts, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0<d) (_ : 1≤r) (level : d+1=r+2*n)
      (hk : 0<k) (_ : cut ≤ d+1+2*n) {Data : Type*} [Fintype Data] (V E H w : ℕ)
      (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w → k*V ≤ 2^w →
      ∃ f : Frame (Fin k × (Fin E ⊕ Raw Data V E w w))
        (Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w),
        (∀ T, k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ cost.bound k V E w (Fintype.card Data) (Fintype.card B.types) (Fintype.card (Cube D)) (d+1) n vol T) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
          (dummy : ∀ i, Fin E → (child i).pack.layout.Site) (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
          (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (rows i)) →
          (∀ i, SegmentReady S (child i).pack.layout (sites i) (rows i) (dummy i) (child i).site field
            (child i).charged (fun j => x (i,.inr j))) →
          (∀ i a, (child i).charged a = true →
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h) →
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
          SelectedFrontReads B level hk field child sites rows dummy (f.eval x) N := by
  obtain ⟨cut,R,t,reconstruct⟩ := reconstruct_frames B (factorEnum D)
  obtain ⟨P,A,p,C,e,hP,select⟩ := classifiedTraceAtWidth_frames B compiled
  obtain ⟨F,b,forward⟩ := traceMotion_frames
  let cost : FrontCosts := ⟨R,t,A,p,C,e,F,b⟩
  refine ⟨P,cut,cost,hP,?_⟩
  intro d r k hd hr level hk hc Data instData V E H w field vol den room fits hV
  let deep := fieldAtLevel (Nat.add_right_comm d (2*n) 1) field
  let home := fun j : Fin (k*E) => (finProdFinEquiv.symm j).1
  obtain ⟨merge,hm,hmerge⟩ := merge_frames Data k V E w
  obtain ⟨reader,hrd,read⟩ := reconstruct (d+1+2*n) (by omega) hc Data (k*V) (k*E) w w hV deep
  obtain ⟨table,selector,hsel,run⟩ := select d r k hd hr level hk (k*V) (k*E) w H w home deep den room fits
  obtain ⟨inverse,hinv,inv⟩ := forward (factorEnum D) B.Bin (d+1) _ w k
  let choose := selector.subst table
  let move := forwardAt level (inverse.subst choose)
  let f := frontWires (occupiedMerge merge) reader move
  refine ⟨f,?_,?_⟩
  · intro T he hw
    simp only [f,frontWires_size,occupiedMerge_size,move,forwardAt_size,Frame.subst_size]
    exact Nat.add_le_add hm (Nat.add_le_add hrd (Nat.add_le_add (hsel T he hw) hinv))
  · intro Port bits K child sites rows dummy x occupied children short midpoint cap
    let saved := (occupiedMerge merge).eval x
    let occ := saved ∘ Sum.inl
    let raw := saved ∘ Sum.inr
    have hraw : raw = merge.eval (fun z => x (z.1,.inr z.2)) := occupiedMerge_raw merge x
    have ready := merge_ready (fun i => (child i).pack) sites rows dummy (fun i => (child i).site)
      field (fun i => (child i).charged) (fun i j => x (i,.inr j)) children hV hmerge
    rw [← hraw] at ready
    obtain ⟨L,physical⟩ := frontChildRead B child sites rows dummy field raw ready short reader read
    let cls := reader.eval raw
    obtain ⟨⟨pick,pull,flags,keys,_,dev⟩,wire⟩ := run child L midpoint (parallelName rows)
      (parallelName_owner rows) cls physical cap
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (pick i,pull i)
    have output : (inverse.subst choose).eval cls =
        motionWires (factorEnum D) pick (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) := by
      rw [funext (Frame.subst_eval inverse choose cls),wire]
      exact inv _ pick pull flags keys
    have moved := forwardAt_eval (factorEnum D) level (inverse.subst choose) cls pick
      (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) output
    rw [← deckSample_motionWires (factorEnum D) (candidateEnum D n) level pick pull] at moved
    refine ⟨occ,raw,cls,L,ω,occupiedMerge_occupied merge x rows occupied,ready,physical,dev,?_⟩
    have savedBits : saved = Sum.elim occ raw := funext fun j => by cases j <;> rfl
    apply (frontWires_eval (occupiedMerge merge) reader move x).trans
    rw [← savedBits]
    exact congrArg (fun z => Sum.elim saved (Sum.elim z cls)) moved

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end
theorem solution.{endpointU0, endpointU1} : type_of% @OAI.Computability.BorderVNP.Shortening.PublicRelative.selectedFront_frames.{endpointU0, endpointU1} := @OAI.Computability.BorderVNP.Shortening.PublicRelative.selectedFront_frames.{endpointU0, endpointU1}
