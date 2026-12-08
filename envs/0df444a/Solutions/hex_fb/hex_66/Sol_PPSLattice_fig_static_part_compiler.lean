-- Prove2me | solution 1 for PPSLattice.fig_static_part_compiler
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:27:39.082854+00:00
-- url     : https://prove2.me/submissions/758a6112-beef-4a24-9be1-0ed802394f79

import Theorems.hex_a3.hex_4b.Thm_PPSLattice_fig_static_circuit_code_polytime

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

namespace QAlgorithms.Complexity
open Function Turing Turing.TM2

private abbrev Instr := Turing.TM2.Stmt (fun _ : Unit => Bool) Unit Bool

/-- Push the bits in reverse order so that the finished stack reads in the original order. -/
private def writeWord : Str → Instr → Instr
  | [], q => q
  | b :: w, q => writeWord w (.push () (fun _ => b) q)

private theorem stepAux_writeWord (w : Str) (q : Instr) (v : Bool) (s : Str) :
    Turing.TM2.stepAux (writeWord w q) v (fun _ => s) =
      Turing.TM2.stepAux q v (fun _ => w ++ s) := by
  induction w generalizing q s with
  | nil => rfl
  | cons b w ih =>
    rw [writeWord, ih, Turing.TM2.stepAux]
    congr 1

private def constantProgram (w : Str) : Instr :=
  .pop () (fun _ b => b.isSome) (.branch id (.goto (fun _ => ())) (writeWord w .halt))

private def constantMachine (w : Str) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := constantProgram w

private def clearingCfg (w : Str) (v : Bool) (s : Str) : (constantMachine w).Cfg where
  l := some ()
  var := v
  stk _ := s

private theorem step_cons (w : Str) (v b : Bool) (s : Str) :
    (constantMachine w).step (clearingCfg w v (b :: s)) =
      some (clearingCfg w true s) := by
  change some (Turing.TM2.stepAux (constantProgram w) v (fun _ => b :: s)) = _
  simp only [constantProgram, Turing.TM2.stepAux, List.head?_cons, Option.isSome_some,
    List.tail_cons, id_eq, Bool.cond_true, clearingCfg]
  congr 1

private theorem step_nil (w : Str) (v : Bool) :
    (constantMachine w).step (clearingCfg w v []) =
      some (haltList (constantMachine w) w) := by
  change some (Turing.TM2.stepAux (constantProgram w) v (fun _ => [])) = _
  have hu :
      Function.update (fun _ : Unit => ([] : Str)) () [] = (fun _ : Unit => ([] : Str)) := by
    funext k
    cases k
    simp
  simp only [constantProgram, Turing.TM2.stepAux, List.head?_nil, Option.isSome_none,
    List.tail_nil, id_eq, Bool.cond_false, hu, stepAux_writeWord, List.append_nil]
  unfold haltList
  congr 1

private theorem init_eq (w s : Str) :
    initList (constantMachine w) s = clearingCfg w false s := by
  unfold initList clearingCfg
  congr 1

private theorem run_clearing (w s : Str) (v : Bool) :
    (flip bind (constantMachine w).step)^[s.length + 1]
      (some (clearingCfg w v s)) = some (haltList (constantMachine w) w) := by
  induction s generalizing v with
  | nil =>
    change (constantMachine w).step (clearingCfg w v []) = _
    exact step_nil w v
  | cons b s ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (constantMachine w).step)^[s.length + 1]
      ((constantMachine w).step (clearingCfg w v (b :: s))) = _
    rw [step_cons]
    exact ih true

/-- Clearing one stack takes one step per input bit; the fixed word is then emitted
by a single finite statement in the final step. -/
theorem polyTimeComputable_const (w : Str) : PolyTimeComputable (fun _ : Str => w) := by
  refine ⟨{ tm := constantMachine w
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun s => ?_ }⟩
  change TM2OutputsInTime (constantMachine w) (s.map id) (some (w.map id))
    ((Polynomial.X + 1 : Polynomial ℕ).eval s.length)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine { steps := s.length + 1, steps_le_m := le_rfl, evals_in_steps := ?_ }
  change (flip bind (constantMachine w).step)^[s.length + 1]
    (some (initList (constantMachine w) (@List.map Bool Bool id s))) =
      some (haltList (constantMachine w) (@List.map Bool Bool id w))
  rw [List.map_id s, List.map_id w, init_eq]
  exact run_clearing w s false

end QAlgorithms.Complexity

namespace PPSLattice

@[simp] theorem figInputLen_figCode (lam N n q : ℕ) {m : ℕ}
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) :
    figInputLen (figCode lam N n q A s e P et tg i mu r) =
      n * (n * Nat.clog 2 q) * Nat.clog 2 q := by
  simp [figInputLen, figCode]

private theorem coins_roundtrip (r : List ℕ) : r.map (decBin ∘ encBin) = r := by
  induction r <;> simp_all

theorem figStaticPrefixFromCode_figCode (lam N n q : ℕ) [NeZero q]
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    figStaticPrefixFromCode (figCode lam N n q A s e P et tg i mu r) =
      figPreOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b := by
  simp [figStaticPrefixFromCode, figCode, coins_roundtrip]
  simp [figStaticPrefixFromFields]
  rfl

@[simp] theorem circSize_figStaticCircuit (w : Str) : circSize (figStaticCircuit w) = 2 :=
  circSize_constCircuit _ _

theorem figStaticCircuit_outputs_valid (w : Str) :
    ∀ j ∈ (figStaticCircuit w).outs, j < figInputLen w + (figStaticCircuit w).gates.length := by
  intro j hj
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
  cases b <;> simp [figStaticCircuit, constCircuit]

theorem figStaticCircuit_eval (lam N n q : ℕ) [NeZero q]
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str)
    (hb : b.length = n * (n * Nat.clog 2 q) * Nat.clog 2 q) :
    (figStaticCircuit (figCode lam N n q A s e P et tg i mu r)).eval b =
      figPreOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b := by
  unfold figStaticCircuit
  rw [constCircuit_eval _ _ _ (by simpa only [figInputLen_figCode] using hb)]
  exact figStaticPrefixFromCode_figCode lam N n q A s e P et tg i mu r b

/-- Polynomial-time generation of the circuit code suffices for a Figure 1 static compiler. -/
theorem fig_static_part_compiler_of_code_polytime
    (h : PolyTimeComputable (fun w => (figStaticCircuit w).code)) :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figPreOut K sC := by
  refine ⟨figStaticCircuit, fun _ _ _ _ => 2, ⟨_, h, fun _ => rfl⟩, ?_, ?_⟩
  · exact ⟨fun _ => encNat 2, polyTimeComputable_const _, fun _ => rfl⟩
  · intro lam N n q hq A s e P et tg i mu r _ _ _ _
    have : NeZero q := ⟨hq.ne_zero⟩
    refine ⟨le_of_eq (circSize_figStaticCircuit _), ?_⟩
    intro b hb
    exact figStaticCircuit_eval lam N n q A s e P et tg i mu r b hb

end PPSLattice

open PPSLattice

theorem solution :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figPreOut K sC :=
  fig_static_part_compiler_of_code_polytime fig_static_circuit_code_polytime
