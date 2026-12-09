-- Prove2me | solution 1 for DynApproxIdx.Main.restricted_index_exists
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:45:54.797812+00:00
-- url     : https://prove2.me/submissions/7c1b479c-69d7-4f34-88d4-11cc3c01c205
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8f.hex_12.Thm_DynApproxIdx_Main_fixed_scale_anchor_ram
import Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
import Theorems.hex_aa.hex_b1.Thm_DynApproxIdx_Main_anchor_record_charging

open DynApproxIdx.Main

private theorem eq_empty_of_seeds_empty {t m : ℕ} {A S : Finset ℕ} {raw : ℕ → Finset ℕ}
    (h : RecoveryGeometry t m A S raw) (hs : S = ∅) : A = ∅ := by
  by_contra hn
  have he : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
  let a := A.max' he
  rcases h.covers a (A.max'_mem he) with hseed | ⟨y,hy,hxy,_⟩
  · simp [hs] at hseed
  · exact (not_lt_of_ge (A.le_max' y hy)) hxy

private theorem correct_trace {k : ℕ} {P T out : List ℕ} {κ : QKind}
    {A : Finset ℕ} {a : AnchorTrace} (hA : (A : Set ℕ) = queryPositions k P T κ)
    (h : RecoveryGeometry T.length P.length A a.seeds a.raw)
    (hout : TraceOutput T.length P.length κ a out) : AnswerOK k P T out κ := by
  have pos (x : ℕ) : x ∈ A ↔ x ∈ queryPositions k P T κ := by
    change x ∈ (A : Set ℕ) ↔ _
    rw [hA]
  have single (hs : (out = [] ∧ a.seeds = ∅) ∨ ∃ x ∈ a.seeds, out = [x]) :
      (out = [] ∧ queryPositions k P T κ = ∅) ∨ ∃ x ∈ queryPositions k P T κ, out = [x] := by
    rcases hs with ⟨ho, hz⟩ | ⟨x,hx,ho⟩
    · exact Or.inl ⟨ho, by rw [← hA, eq_empty_of_seeds_empty h hz, Finset.coe_empty]⟩
    · exact Or.inr ⟨x,(pos x).mp (h.seeds_sound hx),ho⟩
  have allout (hp : out.Perm (recoveryOutput T.length P.length a.seeds a.raw)) :
      out.Nodup ∧ ∀ x, x ∈ out ↔ x ∈ queryPositions k P T κ := by
    obtain ⟨nd, source,_,_⟩ := sparse_block_recovery T.length P.length A a.seeds a.raw h
    exact ⟨hp.nodup_iff.mpr nd, fun x => hp.mem_iff.trans ((source x).trans (pos x))⟩
  cases κ with
  | oneH | oneE => exact single hout
  | allH | allE => exact allout hout

private theorem extend_time {R : DynBrooks.Program} {w j : ℕ} {ω : ℕ → BitVec w}
    {inp : List ℕ} {ops : List (List ℕ)} {old new S : ℝ}
    (h : WithinBounds R ω inp ops j old S) (hle : old ≤ new) : WithinBounds R ω inp ops j new S := by
  obtain ⟨c, hc, ⟨z,ht,hz⟩,hs⟩ := h
  exact ⟨c,hc,⟨z,ht,hz.trans hle⟩,hs⟩

private theorem hard_time {R : DynBrooks.Program} {w : ℕ} {ω : ℕ → BitVec w}
    {k s : ℕ} {σ : List Op} {i : ℕ} {κ : QKind} {P : List ℕ}
    {K F Lpow S : ℝ} {success : Prop} (ht : HardAnchorRun R ω k s σ i κ P success K F Lpow S)
    (hop : σ[i]? = some (.qry κ P)) (hs : success) :
    WithinBounds R ω [k,s] (σ.map Op.words) (i+1) (K*(F+queryCharge k σ i)*Lpow) S := by
  obtain ⟨A,a,hA,g,h,_,cost⟩ := ht
  obtain ⟨u,hu,price,steps⟩ := cost hs
  have occ : (queryPositions k P (textAt σ i) κ).ncard = A.card := by
    rw [← hA, Set.ncard_coe_finset]
  have work := (anchor_record_charging k (textAt σ i).length P.length A a g h).2
  have realwork : (a.work (textAt σ i).length P.length : ℝ) ≤ (a.fanout k : ℝ)*(A.card : ℝ) := by
    exact_mod_cast work
  have payout : u*(a.work (textAt σ i).length P.length : ℝ) ≤ K * hitMultiplier k κ * Lpow * A.card := by
    calc
      _ ≤ u * ((a.fanout k : ℝ) * A.card) := mul_le_mul_of_nonneg_left realwork hu
      _ = (u * (a.fanout k : ℝ)) * A.card := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)
  apply extend_time steps
  cases κ with
  | oneH | oneE => simp [queryCharge, hop, reportingKind]
  | allH =>
    change (OccH k P (textAt σ i)).ncard = A.card at occ
    change u*_ ≤ K * 1 * Lpow * A.card at payout
    simp [queryCharge, hop, reportingKind, occ]
    linarith
  | allE =>
    change (PMEdits.Main.Occ k P (textAt σ i)).ncard = A.card at occ
    change u*_ ≤ K * 3^k * Lpow * A.card at payout
    simp [queryCharge, hop, reportingKind, occ]
    linarith

theorem solution :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ b : ℝ, 0 < b →
      ∃ (R : DynBrooks.Program) (K : ℝ) (d : ℕ), RestrictedIndex c e b R K d := by
  obtain ⟨c,hc,e,machines⟩ := fixed_scale_anchor_ram
  refine ⟨c,hc,e,?_⟩
  intro b hb
  obtain ⟨R,K,d,hK,program⟩ := machines b hb
  refine ⟨R,K,d,hK,?_⟩
  intro k hk s σ hseq w hw
  obtain ⟨good,hprob,hterm,hspace,hinit,hops⟩ := program k hk s σ hseq w hw
  refine ⟨?_,hterm,hspace,?_⟩
  · intro ω i κ P out hq ho
    have row := hops ω i (List.getElem?_eq_some_iff.mp hq).choose
    by_cases hard : k < P.length ∧ P.length ≤ (textAt σ i).length
    · simp only [hq, if_pos hard] at row
      obtain ⟨_,_,hA,_,hg,output,_⟩ := row
      exact correct_trace hA hg (output out ho)
    · simp only [hq, if_neg hard] at row
      exact row.1 out ho
  · apply le_trans (MeasureTheory.measure_mono ?_) hprob
    intro ω bad onGood
    apply bad
    intro j hj
    cases j with
    | zero => exact hinit ω onGood
    | succ i =>
      have row := hops ω i (by omega)
      cases hq : σ[i]? with
      | none =>
        rw [hq] at row
        simpa [queryCharge,hq] using row onGood
      | some o =>
        cases o with
        | ins p x =>
          rw [hq] at row
          simpa [queryCharge,hq] using row onGood
        | del p =>
          rw [hq] at row
          simpa [queryCharge,hq] using row onGood
        | qry κ P =>
          by_cases hard : k < P.length ∧ P.length ≤ (textAt σ i).length
          · simp only [hq, if_pos hard] at row
            exact hard_time row hq onGood
          · simp only [hq, if_neg hard] at row
            exact row.2 onGood
