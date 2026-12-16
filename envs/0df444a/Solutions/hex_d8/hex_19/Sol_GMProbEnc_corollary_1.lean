-- Prove2me | solution 1 for GMProbEnc.corollary_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:49:58.689989+00:00
-- url     : https://prove2.me/submissions/94d0d170-7652-42e1-9947-4aca13a662b1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR
import Theorems.hex_c2.hex_75.Thm_GMProbEnc_corollary_2

set_option autoImplicit false

open Polynomial
namespace GMProbEnc

open PPADSIS.SubexpSIS

private def liftWire (k a : ℕ) : ℕ := if a < 2 * k then a else a + 2 * k

private def liftGate (k : ℕ) : Gate → Gate
  | .and a b => .and (liftWire k a) (liftWire k b)
  | .or a b => .or (liftWire k a) (liftWire k b)
  | .not a => .not (liftWire k a)

private lemma liftGate_args_mem (k : ℕ) (g : Gate) (a : ℕ)
    (ha : a ∈ (liftGate k g).args) : ∃ a0 ∈ g.args, a = liftWire k a0 := by
  cases g with
  | and b c =>
      simp only [liftGate, Gate.args, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h
      · exact ⟨b, by simp [Gate.args], h⟩
      · exact ⟨c, by simp [Gate.args], h⟩
  | or b c =>
      simp only [liftGate, Gate.args, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h
      · exact ⟨b, by simp [Gate.args], h⟩
      · exact ⟨c, by simp [Gate.args], h⟩
  | not b =>
      simp only [liftGate, Gate.args, List.mem_cons, List.not_mem_nil, or_false] at ha
      exact ⟨b, by simp [Gate.args], ha⟩

private def liftCircuit (k : ℕ) (C : Circuit (2 * k + 2 * k) 1) :
    Circuit (2 * k + 2 * k + 2 * k) 1 where
  gates := C.gates.map (liftGate k)
  out := fun o => liftWire k (C.out o)
  wf_gates := by
    intro j hj a ha
    have hj' : j < C.gates.length := by simpa using hj
    have hget : (List.map (liftGate k) C.gates).get ⟨j, hj⟩ =
        liftGate k (C.gates.get ⟨j, hj'⟩) := by
      simp [List.getElem_map]
    rw [hget] at ha
    obtain ⟨a0, ha0, rfl⟩ := liftGate_args_mem k _ a ha
    have hlt0 : a0 < 2 * k + 2 * k + j := C.wf_gates j hj' a0 ha0
    unfold liftWire
    split_ifs with h2
    · omega
    · omega
  wf_out := by
    intro o
    have hwf := C.wf_out o
    have hlen : (C.gates.map (liftGate k)).length = C.gates.length := by simp
    unfold liftWire
    split_ifs with h
    · simp only [hlen]
      omega
    · simp only [hlen]
      omega


private lemma bitsBE_length (w a : ℕ) : (bitsBE w a).length = w := by
  induction w generalizing a with
  | zero => simp [bitsBE]
  | succ w ih => simp [bitsBE, ih]

private lemma qrInput_get_lift (k n s x a : ℕ) (ha : a < 2 * k + 2 * k) :
    (qrInput3 k n s x).getD (liftWire k a) false =
      (qrInput k n x).getD a false := by
  have hlen : (bitsBE (2 * k) n).length = 2 * k := bitsBE_length _ _
  have hlen2 : (bitsBE (2 * k) s).length = 2 * k := bitsBE_length _ _
  have hlen3 : (bitsBE (2 * k) x).length = 2 * k := bitsBE_length _ _
  have hlen12 : (bitsBE (2 * k) n ++ bitsBE (2 * k) s).length =
      2 * k + 2 * k := by simp [hlen, hlen2]
  unfold qrInput3 qrInput
  by_cases h : a < 2 * k
  · have hl : liftWire k a = a := by simp [liftWire, h]
    rw [hl]
    have houter : ((bitsBE (2 * k) n ++ bitsBE (2 * k) s) ++
        bitsBE (2 * k) x).getD a false =
        (bitsBE (2 * k) n ++ bitsBE (2 * k) s).getD a false :=
      List.getD_append _ _ false a (by rw [hlen12]; omega)
    have hinner : (bitsBE (2 * k) n ++ bitsBE (2 * k) s).getD a false =
        (bitsBE (2 * k) n).getD a false :=
      List.getD_append _ _ false a (by rw [hlen]; exact h)
    have hold : (bitsBE (2 * k) n ++ bitsBE (2 * k) x).getD a false =
        (bitsBE (2 * k) n).getD a false :=
      List.getD_append _ _ false a (by rw [hlen]; exact h)
    rw [houter, hinner, hold]
  · have hge : 2 * k ≤ a := le_of_not_gt h
    have hl : liftWire k a = a + 2 * k := by simp [liftWire, h]
    rw [hl]
    have hlen4 : 2 * k + 2 * k ≤ a + 2 * k := by omega
    have hnew : ((bitsBE (2 * k) n ++ bitsBE (2 * k) s) ++
        bitsBE (2 * k) x).getD (a + 2 * k) false =
        (bitsBE (2 * k) x).getD ((a + 2 * k) - (2 * k + 2 * k)) false := by
      simpa [hlen12] using
        (List.getD_append_right (bitsBE (2 * k) n ++ bitsBE (2 * k) s)
          (bitsBE (2 * k) x) false (a + 2 * k) (by rw [hlen12]; exact hlen4))
    have hnew' : (a + 2 * k) - (2 * k + 2 * k) = a - 2 * k := by omega
    have hold : (bitsBE (2 * k) n ++ bitsBE (2 * k) x).getD a false =
        (bitsBE (2 * k) x).getD (a - 2 * k) false := by
      simpa [hlen] using
        (List.getD_append_right (bitsBE (2 * k) n) (bitsBE (2 * k) x)
          false a (by rw [hlen]; exact hge))
    rw [hnew, hnew', hold]


private lemma liftGate_eval (k : ℕ) (g : Gate) (vo vn : List Bool) (j : ℕ)
    (hargs : ∀ a ∈ g.args, a < 2 * k + 2 * k + j)
    (hrel : ∀ a < 2 * k + 2 * k + j,
      vn.getD (liftWire k a) false = vo.getD a false) :
    (liftGate k g).eval vn = g.eval vo := by
  cases g with
  | and a b =>
      have ha : a < 2 * k + 2 * k + j := hargs a (by simp [Gate.args])
      have hb : b < 2 * k + 2 * k + j := hargs b (by simp [Gate.args])
      simp only [liftGate, Gate.eval]
      rw [hrel a ha, hrel b hb]
  | or a b =>
      have ha : a < 2 * k + 2 * k + j := hargs a (by simp [Gate.args])
      have hb : b < 2 * k + 2 * k + j := hargs b (by simp [Gate.args])
      simp only [liftGate, Gate.eval]
      rw [hrel a ha, hrel b hb]
  | not a =>
      have ha : a < 2 * k + 2 * k + j := hargs a (by simp [Gate.args])
      simp only [liftGate, Gate.eval]
      rw [hrel a ha]

private lemma foldl_lift (k : ℕ) :
    ∀ (gs : List Gate) (j : ℕ) (vo vn : List Bool),
      vo.length = 2 * k + 2 * k + j →
      vn.length = 2 * k + 2 * k + 2 * k + j →
      (∀ a < 2 * k + 2 * k + j,
        vn.getD (liftWire k a) false = vo.getD a false) →
      (∀ (t : ℕ) (ht : t < gs.length) (a : ℕ),
        a ∈ (gs.get ⟨t, ht⟩).args → a < 2 * k + 2 * k + (j + t)) →
      let vo' := gs.foldl (fun vals g => vals ++ [g.eval vals]) vo
      let vn' := (gs.map (liftGate k)).foldl
          (fun vals g => vals ++ [g.eval vals]) vn
      vo'.length = 2 * k + 2 * k + (j + gs.length) ∧
      vn'.length = 2 * k + 2 * k + 2 * k + (j + gs.length) ∧
      (∀ a < 2 * k + 2 * k + (j + gs.length),
        vn'.getD (liftWire k a) false = vo'.getD a false) := by
  intro gs
  induction gs with
  | nil =>
      intro j vo vn hvo hvn hrel hwf
      refine ⟨?_, ?_, ?_⟩
      · simpa using hvo
      · simpa using hvn
      · simpa using hrel
  | cons g rest ih =>
      intro j vo vn hvo hvn hrel hwf
      have hargs : ∀ a ∈ g.args, a < 2 * k + 2 * k + j := by
        intro a ha
        exact hwf 0 (by simp) a (by simpa using ha)
      have hgate : (liftGate k g).eval vn = g.eval vo := by
        exact liftGate_eval k g vo vn j hargs hrel
      let vo1 := vo ++ [g.eval vo]
      let vn1 := vn ++ [(liftGate k g).eval vn]
      have hvo1len : vo1.length = 2 * k + 2 * k + (j + 1) := by
        simp [vo1, hvo]
        omega
      have hvn1len : vn1.length = 2 * k + 2 * k + 2 * k + (j + 1) := by
        simp [vn1, hvn]
        omega
      have hrel1 : ∀ a < 2 * k + 2 * k + (j + 1),
          vn1.getD (liftWire k a) false = vo1.getD a false := by
        intro a ha1
        by_cases ha : a < 2 * k + 2 * k + j
        · have hvindex : liftWire k a < vn.length := by
            unfold liftWire
            split_ifs with h2 <;> omega
          have hovindex : a < vo.length := by omega
          have hleft_vo : vo1.getD a false = vo.getD a false := by
            simp only [vo1]
            exact List.getD_append _ _ false a hovindex
          have hleft_vn : vn1.getD (liftWire k a) false =
              vn.getD (liftWire k a) false := by
            simp only [vn1]
            exact List.getD_append _ _ false _ hvindex
          rw [hleft_vo, hleft_vn, hrel a ha]
        · have haeq : a = 2 * k + 2 * k + j := by omega
          subst haeq
          have hlift_eq : liftWire k (2 * k + 2 * k + j) =
              2 * k + 2 * k + 2 * k + j := by
            unfold liftWire
            have hnot : ¬ (2 * k + 2 * k + j < 2 * k) := by omega
            simp [hnot]
            omega
          have hvo_last : vo1.getD (2 * k + 2 * k + j) false = g.eval vo := by
            simp only [vo1]
            have hdr := List.getD_append_right (l := vo) (l' := [g.eval vo])
              (d := false) (n := 2 * k + 2 * k + j) (by rw [hvo])
            rw [hdr, hvo]
            simp
          have hvn_last : vn1.getD (liftWire k (2 * k + 2 * k + j)) false =
              (liftGate k g).eval vn := by
            simp only [vn1]
            rw [hlift_eq]
            have hdr := List.getD_append_right (l := vn)
              (l' := [(liftGate k g).eval vn]) (d := false)
              (n := 2 * k + 2 * k + 2 * k + j) (by rw [hvn])
            rw [hdr, hvn]
            simp
          rw [hvn_last, hvo_last, hgate]
      have hwf_rest : ∀ (t : ℕ) (ht : t < rest.length) (a : ℕ),
          a ∈ (rest.get ⟨t, ht⟩).args → a < 2 * k + 2 * k + (j + 1 + t) := by
        intro t ht a ha
        have ht1 : t + 1 < (g :: rest).length := by simp; omega
        have hget : (g :: rest).get ⟨t + 1, ht1⟩ = rest.get ⟨t, ht⟩ := by
          simp [List.get_eq_getElem, List.getElem_cons_succ]
        have hb := hwf (t + 1) ht1 a (by simpa [hget] using ha)
        have hEq : j + (t + 1) = j + 1 + t := by omega
        simpa [hEq] using hb
      have hres := ih (j + 1) vo1 vn1 hvo1len hvn1len hrel1 hwf_rest
      simpa [List.map_cons, List.foldl_cons, vo1, vn1, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hres


private lemma liftWire_lt_oldN (k a : ℕ) (ha : a < 2 * k + 2 * k) :
    liftWire k a < 2 * k + 2 * k + 2 * k := by
  unfold liftWire
  split_ifs with h <;> omega

private lemma ofFn_wires_getD {m a : ℕ} {str : List Bool} (ha : a < m) :
    (List.ofFn (wires m str)).getD a false = str.getD a false := by
  have hlen : a < (List.ofFn (wires m str)).length := by simpa using ha
  rw [List.getD_eq_getElem _ _ hlen]
  simp [wires, List.getElem_ofFn]

private lemma liftCircuit_bit (k : ℕ) (C : Circuit (2 * k + 2 * k) 1)
    (n s x : ℕ) :
    (liftCircuit k C).bit (qrInput3 k n s x) = C.bit (qrInput k n x) := by
  unfold Circuit.bit Circuit.eval
  let vo := List.ofFn (wires (2 * k + 2 * k) (qrInput k n x))
  let vn := List.ofFn (wires (2 * k + 2 * k + 2 * k) (qrInput3 k n s x))
  have hvo : vo.length = 2 * k + 2 * k + 0 := by simp [vo]
  have hvn : vn.length = 2 * k + 2 * k + 2 * k + 0 := by simp [vn]
  have hrel : ∀ a < 2 * k + 2 * k + 0,
      vn.getD (liftWire k a) false = vo.getD a false := by
    intro a ha
    have ha' : a < 2 * k + 2 * k := by simpa using ha
    have hl : liftWire k a < 2 * k + 2 * k + 2 * k := liftWire_lt_oldN k a ha'
    have h1 : vn.getD (liftWire k a) false =
        (qrInput3 k n s x).getD (liftWire k a) false := by
      dsimp only [vn]
      exact ofFn_wires_getD (m := 2 * k + 2 * k + 2 * k)
        (str := qrInput3 k n s x) (a := liftWire k a) hl
    have h2 : vo.getD a false = (qrInput k n x).getD a false := by
      dsimp only [vo]
      exact ofFn_wires_getD (m := 2 * k + 2 * k)
        (str := qrInput k n x) (a := a) ha'
    rw [h1, h2, qrInput_get_lift k n s x a ha']
  have hwf : ∀ (t : ℕ) (ht : t < C.gates.length) (a : ℕ),
      a ∈ (C.gates.get ⟨t, ht⟩).args →
        a < 2 * k + 2 * k + (0 + t) := by
    intro t ht a ha
    simpa using C.wf_gates t ht a ha
  have hlift := foldl_lift k C.gates 0 vo vn hvo hvn hrel hwf
  have hout : C.out 0 < 2 * k + 2 * k + (0 + C.gates.length) := by
    have h := C.wf_out 0
    simp only [Nat.zero_add]
    omega
  have hrelout := hlift.2.2 (C.out 0) hout
  change (List.getD (List.foldl (fun vals g => vals ++ [Gate.eval vals g])
      (List.ofFn (wires (2 * k + 2 * k + 2 * k) (qrInput3 k n s x)))
      (List.map (liftGate k) C.gates)) (liftWire k (C.out 0)) false) =
    (List.getD (List.foldl (fun vals g => vals ++ [Gate.eval vals g])
      (List.ofFn (wires (2 * k + 2 * k) (qrInput k n x)))
      C.gates) (C.out 0) false)
  exact hrelout


private lemma liftCircuit_size (k : ℕ) (C : Circuit (2 * k + 2 * k) 1) :
    (liftCircuit k C).size = C.size := by
  simp [liftCircuit, Circuit.size]

end GMProbEnc

open GMProbEnc

theorem solution (hQRA : QRA) (P₁ P₂ : ℕ[X]) (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂)
    (Q : ℕ[X]) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ C : Circuit (2 * k + 2 * k) 1,
      AtLeastFraction (H k)
          (fun n => Approximates (Zone n) (Qn n)
            (fun x => C.bit (qrInput k n x)) (recip P₂ k))
          (recip P₁ k) →
        Q.eval k < C.size := by
  classical
  have hPone : PosPoly (1 : ℕ[X]) := by
    intro k
    simp
  let IsBad : (k : ℕ) → Circuit (2 * k + 2 * k) 1 → Prop := fun k C =>
    C.size ≤ Q.eval k ∧
      AtLeastFraction (H k)
        (fun n => Approximates (Zone n) (Qn n)
          (fun x => C.bit (qrInput k n x)) (recip P₂ k))
        (recip P₁ k)
  let E : ℕ → Finset ℕ := fun k =>
    if h : ∃ C : Circuit (2 * k + 2 * k) 1, IsBad k C then
      (H k).filter (fun n => Approximates (Zone n) (Qn n)
        (fun x => (Classical.choose h).bit (qrInput k n x)) (recip P₂ k))
    else H k
  have hE : ∀ k, E k ⊆ H k := by
    intro k n hn
    dsimp only [E] at hn ⊢
    split_ifs at hn with h
    · exact (Finset.mem_filter.mp hn).1
    · exact hn
  have hEfrac : ∀ k, (H k).card ≤ P₁.eval k * (E k).card := by
    intro k
    by_cases h : ∃ C : Circuit (2 * k + 2 * k) 1, IsBad k C
    · let C0 : Circuit (2 * k + 2 * k) 1 := Classical.choose h
      have hC0 : IsBad k C0 := Classical.choose_spec h
      have hEk : E k = (H k).filter (fun n => Approximates (Zone n) (Qn n)
          (fun x => C0.bit (qrInput k n x)) (recip P₂ k)) := by
        dsimp only [E]
        rw [dif_pos h]
      rw [hEk]
      have hAt : recip P₁ k * ((H k).card : ℝ) ≤
          ((Finset.filter (fun n => Approximates (Zone n) (Qn n)
            (fun x => C0.bit (qrInput k n x)) (recip P₂ k)) (H k)).card : ℝ) := by
        simpa [AtLeastFraction] using hC0.2
      have hPpos : (0 : ℝ) < ((P₁.eval k : ℕ) : ℝ) := by
        have hh := hP₁ k
        exact_mod_cast hh
      have hreal : ((H k).card : ℝ) ≤
          ((P₁.eval k : ℕ) : ℝ) *
            ((Finset.filter (fun n => Approximates (Zone n) (Qn n)
              (fun x => C0.bit (qrInput k n x)) (recip P₂ k)) (H k)).card : ℝ) := by
        have hAt' : ((H k).card : ℝ) * (1 / ((P₁.eval k : ℕ) : ℝ)) ≤
            ((Finset.filter (fun n => Approximates (Zone n) (Qn n)
              (fun x => C0.bit (qrInput k n x)) (recip P₂ k)) (H k)).card : ℝ) := by
          have hAt2 := hAt
          rw [recip] at hAt2
          calc ((H k).card : ℝ) * (1 / ((P₁.eval k : ℕ) : ℝ))
              = (1 / ((P₁.eval k : ℕ) : ℝ)) * ((H k).card : ℝ) := by ring
            _ ≤ _ := hAt2
        have hmul := mul_le_mul_of_nonneg_left hAt' (le_of_lt hPpos)
        have hcancel : ((P₁.eval k : ℕ) : ℝ) *
            (((H k).card : ℝ) * (1 / ((P₁.eval k : ℕ) : ℝ))) =
            ((H k).card : ℝ) := by
          have hne : ((P₁.eval k : ℕ) : ℝ) ≠ 0 := hPpos.ne'
          calc ((P₁.eval k : ℕ) : ℝ) *
              (((H k).card : ℝ) * (1 / ((P₁.eval k : ℕ) : ℝ)))
              = ((H k).card : ℝ) * (((P₁.eval k : ℕ) : ℝ) *
                  (1 / ((P₁.eval k : ℕ) : ℝ))) := by ring
            _ = ((H k).card : ℝ) * 1 := by rw [mul_one_div_cancel hne]
            _ = ((H k).card : ℝ) := by ring
        rw [hcancel] at hmul
        linarith
      exact_mod_cast hreal
    · have hEk : E k = H k := by
        dsimp only [E]
        rw [dif_neg h]
      rw [hEk]
      have hpos := hP₁ k
      calc (H k).card = 1 * (H k).card := by rw [one_mul]
        _ ≤ P₁.eval k * (H k).card :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpos)
  have hSfrac : ∀ k, ∀ n ∈ E k,
      (NonRes n).card ≤ (1 : ℕ[X]).eval k * (NonRes n).card := by
    intro k n hn
    simp
  obtain ⟨K, hK⟩ := corollary_2 hQRA P₁ (1 : ℕ[X]) P₂ hP₁ hPone hP₂
    E hE hEfrac (fun n => NonRes n) (fun k n hn => Finset.Subset.refl _) hSfrac Q
  refine ⟨K, ?_⟩
  intro k hk C hC
  by_contra hnot
  have hsize_le : C.size ≤ Q.eval k := le_of_not_gt hnot
  have hbad : ∃ C' : Circuit (2 * k + 2 * k) 1, IsBad k C' :=
    ⟨C, hsize_le, hC⟩
  let C0 : Circuit (2 * k + 2 * k) 1 := Classical.choose hbad
  have hC0 : IsBad k C0 := Classical.choose_spec hbad
  have hEk : E k = (H k).filter (fun n => Approximates (Zone n) (Qn n)
      (fun x => C0.bit (qrInput k n x)) (recip P₂ k)) := by
    dsimp only [E]
    rw [dif_pos hbad]
  have hC0_approx : ∀ n ∈ E k, ∀ s ∈ NonRes n,
      Approximates (Zone n) (Qn n)
        (fun x => (liftCircuit k C0).bit (qrInput3 k n s x)) (recip P₂ k) := by
    intro n hn s hs
    rw [hEk] at hn
    have happrox := (Finset.mem_filter.mp hn).2
    have hbit : (fun x => (liftCircuit k C0).bit (qrInput3 k n s x)) =
        (fun x => C0.bit (qrInput k n x)) := by
      funext x
      exact liftCircuit_bit k C0 n s x
    simpa [hbit] using happrox
  have hbound := hK k hk (liftCircuit k C0) hC0_approx
  have hlt : Q.eval k < C0.size := by
    simpa [liftCircuit_size] using hbound
  exact absurd hC0.1 (not_le.mpr hlt)
