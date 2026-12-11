-- Prove2me | solution 1 for ChvatalOneHard398.SAT.proposition_16_exact_size
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T11:26:27.064484+00:00
-- url     : https://prove2.me/submissions/b9e75fdf-044b-4065-80c1-e647c4b442d7

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding

namespace ChvatalOneHard398.SAT

abbrev ArithState := Functional × ℕ × List ℕ

noncomputable def arithStep (r : List ℕ) (u th z : ℕ) (sub : Bool) (l : ℕ) (s : ArithState) : ArithState :=
  ((pushGate s.1 [r.getD l z, u, s.2.1] 2 (digitFunction sub (th.testBit l))).1,
   (pushGate s.1 [r.getD l z, u, s.2.1] 2 (digitFunction sub (th.testBit l))).2[1]!,
   s.2.2 ++ [(pushGate s.1 [r.getD l z, u, s.2.1] 2 (digitFunction sub (th.testBit l))).2[0]!])

theorem arith_loop_gen (xs : List ℕ) (r : List ℕ) (u th z : ℕ) (sub : Bool)
    (X0 : Functional) (c0 : ℕ) (res0 : List ℕ) :
    ∃ (X1 : Functional) (c1 : ℕ) (res1 : List ℕ),
      (forIn xs (X0, c0, res0) (fun l s => (pure (ForInStep.yield (arithStep r u th z sub l s)) : Id (ForInStep ArithState))))
        = (pure (X1, c1, res1) : Id ArithState) ∧
      X1.gates.length = X0.gates.length + xs.length ∧
      X1.fixings = X0.fixings ∧
      X1.free = X0.free ∧
      X1.choices = X0.choices ∧
      res1.length = res0.length + xs.length ∧
      (∀ j, X0.gates.length ≤ j → j < X1.gates.length →
        (X1.gates[j]!).inputs.length = 3 ∧ (X1.gates[j]!).outputs = 2 ∧ (X1.gates[j]!).table.length = 2 ^ (X1.gates[j]!).inputs.length) ∧
      X1.gates.take X0.gates.length = X0.gates := by
  induction xs generalizing X0 c0 res0 with
  | nil =>
    refine ⟨X0, c0, res0, rfl, by simp, rfl, rfl, rfl, by simp, ?_, ?_⟩
    · intro j hj1 hj2; simp at hj2 ⊢; omega
    · simp
  | cons l xs ih =>
    have hstep : arithStep r u th z sub l (X0, c0, res0) =
        ((pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).1,
         (pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).2[1]!,
         res0 ++ [(pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).2[0]!]) := rfl
    obtain ⟨X1, c1, res1, hloop, hglen, hfix, hfree, hchoices, hrlen, hshape, htake⟩ :=
      ih (X0 := (pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).1)
        (c0 := (pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).2[1]!)
        (res0 := res0 ++ [(pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).2[0]!])
    have hpglen : (pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).1.gates.length
        = X0.gates.length + 1 := by simp [pushGate]
    have hpg : (pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).1.gates
        = X0.gates ++ [⟨[r.getD l z, u, c0], 2, truthTable 3 (digitFunction sub (th.testBit l))⟩] := rfl
    refine ⟨X1, c1, res1, ?_, ?_, by rw [hfix]; rfl, by rw [hfree]; rfl, by rw [hchoices]; rfl, ?_, ?_, ?_⟩
    · simp only [List.forIn_cons]
      rw [hstep]
      exact hloop
    · rw [hglen, hpglen]; simp; omega
    · rw [hrlen]; simp; omega
    · intro j hj1 hj2
      rcases (Nat.lt_or_ge j (X0.gates.length+1)) with hlt | hge
      · have hjeq : j = X0.gates.length := by omega
        subst hjeq
        have htake1 : X1.gates.take (X0.gates.length + 1) =
            X0.gates ++ [⟨[r.getD l z, u, c0], 2, truthTable 3 (digitFunction sub (th.testBit l))⟩] := by
          rw [hpglen] at htake; rw [htake, hpg]
        have hget : X1.gates[X0.gates.length]! =
            (⟨[r.getD l z, u, c0], 2, truthTable 3 (digitFunction sub (th.testBit l))⟩ : Gate) := by
          have h2 := congrArg (fun xs => xs[X0.gates.length]!) htake1
          have h3 : (X0.gates ++ [⟨[r.getD l z, u, c0], 2, truthTable 3 (digitFunction sub (th.testBit l))⟩] : List Gate)[X0.gates.length]! =
              (⟨[r.getD l z, u, c0], 2, truthTable 3 (digitFunction sub (th.testBit l))⟩ : Gate) := by
            simp
          rw [show (X1.gates.take (X0.gates.length + 1))[X0.gates.length]! = X1.gates[X0.gates.length]! from by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hlt, ← List.getElem!_eq_getElem?_getD]] at h2
          rw [h3] at h2
          exact h2
        rw [hget]; refine ⟨rfl, rfl, ?_⟩; simp [truthTable]
      · have hj1' : (pushGate X0 [r.getD l z, u, c0] 2 (digitFunction sub (th.testBit l))).1.gates.length ≤ j := by
          rw [hpglen]; omega
        exact hshape j hj1' hj2
    · have h1 : X1.gates.take X0.gates.length =
          (X1.gates.take (X0.gates.length + 1)).take X0.gates.length := by
        rw [List.take_take]
        have : min X0.gates.length (X0.gates.length + 1) = X0.gates.length := by omega
        rw [this]
      rw [h1]
      have htake' : X1.gates.take (X0.gates.length + 1) =
          X0.gates ++ [⟨[r.getD l z, u, c0], 2, truthTable 3 (digitFunction sub (th.testBit l))⟩] := by
        rw [hpglen] at htake; rw [htake, hpg]
      rw [htake']
      simp

-- arithmetic corollary
theorem arithmetic_spec (X : Functional) (L : ℕ) (r : List ℕ) (u th z : ℕ) (sub fix : Bool) :
    (arithmetic X L r u th z sub fix).1.gates.length = X.gates.length + L ∧
    (arithmetic X L r u th z sub fix).1.fixings.length ≤ X.fixings.length + 1 ∧
    (arithmetic X L r u th z sub fix).1.free = X.free ∧
    (arithmetic X L r u th z sub fix).1.choices = X.choices ∧
    (arithmetic X L r u th z sub fix).2.1.length = L ∧
    (∀ j, X.gates.length ≤ j → j < (arithmetic X L r u th z sub fix).1.gates.length →
      ((arithmetic X L r u th z sub fix).1.gates[j]!).inputs.length = 3 ∧
      ((arithmetic X L r u th z sub fix).1.gates[j]!).outputs = 2 ∧
      ((arithmetic X L r u th z sub fix).1.gates[j]!).table.length = 2 ^ ((arithmetic X L r u th z sub fix).1.gates[j]!).inputs.length) ∧
    (arithmetic X L r u th z sub fix).1.gates.take X.gates.length = X.gates := by
  obtain ⟨X1, c1, res1, hloop, hglen, hfix, hfree, hchoices, hrlen, hshape, htake⟩ :=
    arith_loop_gen (List.range L) r u th z sub X z []
  have hstep_eq : (fun l __s => pure (ForInStep.yield
        ((pushGate __s.1 [r.getD l z, u, __s.2.1] 2 (digitFunction sub (th.testBit l))).1,
          (pushGate __s.1 [r.getD l z, u, __s.2.1] 2 (digitFunction sub (th.testBit l))).2[1]!,
          __s.2.2 ++ [(pushGate __s.1 [r.getD l z, u, __s.2.1] 2 (digitFunction sub (th.testBit l))).2[0]!]))) =
      (fun l s => (pure (ForInStep.yield (arithStep r u th z sub l s)) : Id (ForInStep ArithState))) := rfl
  unfold arithmetic
  simp only [Id.run]
  rw [hstep_eq, hloop]
  by_cases hfixb : fix = true
  · simp only [hfixb, if_true]
    refine ⟨by change (fixOutput X1 c1 false).gates.length = X.gates.length + L; simp [fixOutput, hglen], by change (fixOutput X1 c1 false).fixings.length ≤ X.fixings.length + 1; simp [fixOutput, hfix], by change X1.free = X.free; exact hfree, by change X1.choices = X.choices; exact hchoices, by change res1.length = L; simp [hrlen], ?_, by change (fixOutput X1 c1 false).gates.take X.gates.length = X.gates; simp [fixOutput, htake]⟩
    intro j hj1 hj2
    change j < (fixOutput X1 c1 false).gates.length at hj2
    simp only [fixOutput] at hj2 ⊢
    exact hshape j hj1 hj2
  · simp only [hfixb]
    refine ⟨by change X1.gates.length = X.gates.length + L; simp [hglen], by change X1.fixings.length ≤ X.fixings.length + 1; simp [hfix], by change X1.free = X.free; exact hfree, by change X1.choices = X.choices; exact hchoices, by change res1.length = L; simp [hrlen], ?_, by change X1.gates.take X.gates.length = X.gates; simp [htake]⟩
    intro j hj1 hj2
    exact hshape j hj1 hj2

-- residueTemplate loop
abbrev ResState := Functional × List ℕ × IntLinear

noncomputable def resStep (weights : List ℕ) (K : ℕ) (zero one : ℕ) (i : ℕ) (s : ResState) : ResState :=
  let L := residueBits K
  let a := weights[i]!
  let add := arithmetic s.1 L s.2.1 i (a % K) zero false true
  let cmp := arithmetic add.1 L add.2.1 one K zero true false
  let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)])
  let sub := arithmetic q.1 L add.2.1 q.2[0]! K zero true true
  (sub.1, sub.2.1, s.2.2 ++ [(i, ((a / K : ℕ) : ℤ)), (q.2[0]!, 1)])

theorem resStep_spec (weights : List ℕ) (K : ℕ) (zero one : ℕ) (i : ℕ) (s : ResState) :
    (resStep weights K zero one i s).1.gates.length = s.1.gates.length + 3 * residueBits K + 1 ∧
    (resStep weights K zero one i s).1.fixings.length ≤ s.1.fixings.length + 3 ∧
    (resStep weights K zero one i s).1.free = s.1.free ∧
    (resStep weights K zero one i s).1.choices = s.1.choices ∧
    (resStep weights K zero one i s).2.1.length = residueBits K ∧
    (∀ j, s.1.gates.length ≤ j → j < (resStep weights K zero one i s).1.gates.length →
      (((resStep weights K zero one i s).1.gates[j]!).inputs.length = 3 ∧ ((resStep weights K zero one i s).1.gates[j]!).outputs = 2 ∧ ((resStep weights K zero one i s).1.gates[j]!).table.length = 2 ^ ((resStep weights K zero one i s).1.gates[j]!).inputs.length) ∨
      (((resStep weights K zero one i s).1.gates[j]!).inputs.length = 1 ∧ ((resStep weights K zero one i s).1.gates[j]!).outputs = 1 ∧ ((resStep weights K zero one i s).1.gates[j]!).table.length = 2 ^ ((resStep weights K zero one i s).1.gates[j]!).inputs.length)) ∧
    (resStep weights K zero one i s).1.gates.take s.1.gates.length = s.1.gates ∧
    (resStep weights K zero one i s).2.2.length = s.2.2.length + 2 := by
  set L := residueBits K with hL
  set add := arithmetic s.1 L s.2.1 i (weights[i]! % K) zero false true with hadd
  set cmp := arithmetic add.1 L add.2.1 one K zero true false with hcmp
  set q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)]) with hq
  set sub := arithmetic q.1 L add.2.1 q.2[0]! K zero true true with hsub
  have hres : resStep weights K zero one i s = (sub.1, sub.2.1, s.2.2 ++ [(i, ((weights[i]! / K : ℕ) : ℤ)), (q.2[0]!, 1)]) := rfl
  obtain ⟨a1len, a1fix, a1free, a1ch, a1res, a1sh, a1take⟩ := arithmetic_spec s.1 L s.2.1 i (weights[i]! % K) zero false true
  obtain ⟨a2len, a2fix, a2free, a2ch, a2res, a2sh, a2take⟩ := arithmetic_spec add.1 L add.2.1 one K zero true false
  obtain ⟨a3len, a3fix, a3free, a3ch, a3res, a3sh, a3take⟩ := arithmetic_spec q.1 L add.2.1 q.2[0]! K zero true true
  rw [← hadd] at a1len a1fix a1free a1ch a1res a1sh a1take
  rw [← hcmp] at a2len a2fix a2free a2ch a2res a2sh a2take
  rw [← hsub] at a3len a3fix a3free a3ch a3res a3sh a3take
  have hqlen : q.1.gates.length = cmp.1.gates.length + 1 := by simp [hq, pushGate]
  have hqgates : q.1.gates = cmp.1.gates ++ [⟨[cmp.2.2], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩] := rfl
  have hqfix : q.1.fixings.length = cmp.1.fixings.length := rfl
  have hqfree : q.1.free = cmp.1.free := rfl
  have hqch : q.1.choices = cmp.1.choices := rfl
  rw [hres]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show sub.1.gates.length = s.1.gates.length + 3 * residueBits K + 1
    rw [a3len, hqlen, a2len, a1len]; omega
  · show sub.1.fixings.length ≤ s.1.fixings.length + 3
    omega
  · show sub.1.free = s.1.free
    rw [a3free, hqfree, a2free, a1free]
  · show sub.1.choices = s.1.choices
    rw [a3ch, hqch, a2ch, a1ch]
  · show sub.2.1.length = residueBits K
    exact a3res
  · intro j hj1 hj2
    have hsublen : sub.1.gates.length = s.1.gates.length + 3 * L + 1 := by
      rw [a3len, hqlen, a2len, a1len]; omega
    have htakeget : ∀ {α : Type} [Inhabited α] (l : List α) {j n : ℕ} (h : j < n),
        (l.take n)[j]! = l[j]! := by
      intro α _ l j n h
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
    show ((sub.1.gates[j]!).inputs.length = 3 ∧ (sub.1.gates[j]!).outputs = 2 ∧ (sub.1.gates[j]!).table.length = 2 ^ (sub.1.gates[j]!).inputs.length) ∨
      ((sub.1.gates[j]!).inputs.length = 1 ∧ (sub.1.gates[j]!).outputs = 1 ∧ (sub.1.gates[j]!).table.length = 2 ^ (sub.1.gates[j]!).inputs.length)
    rcases Nat.lt_or_ge j q.1.gates.length with hjq | hjq
    · have e1 : sub.1.gates[j]! = q.1.gates[j]! := by
        rw [← htakeget sub.1.gates hjq, a3take]
      rw [e1]
      rcases Nat.lt_or_ge j cmp.1.gates.length with hjc | hjc
      · have e2 : q.1.gates[j]! = cmp.1.gates[j]! := by
          rw [hqgates]
          have hget : (cmp.1.gates ++ [⟨[cmp.2.2], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩] : List Gate)[j]! = cmp.1.gates[j]! := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hjc]
          exact hget
        rw [e2]
        rcases Nat.lt_or_ge j add.1.gates.length with hja | hja
        · have e3 : cmp.1.gates[j]! = add.1.gates[j]! := by
            rw [← htakeget cmp.1.gates hja, a2take]
          rw [e3]
          exact Or.inl (a1sh j hj1 (by rw [a1len] at hja ⊢; omega))
        · have e3 : cmp.1.gates[j]! = cmp.1.gates[j]! := rfl
          exact Or.inl (a2sh j hja hjc)
      · have hjeq : j = cmp.1.gates.length := by omega
        subst hjeq
        have e2 : q.1.gates[cmp.1.gates.length]! =
            (⟨[cmp.2.2], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩ : Gate) := by
          rw [hqgates]; simp
        rw [e2]
        exact Or.inr ⟨rfl, rfl, by simp [truthTable]⟩
    · have h := a3sh j hjq hj2
      exact Or.inl h
  · show sub.1.gates.take s.1.gates.length = s.1.gates
    have h1 : sub.1.gates.take s.1.gates.length =
        (q.1.gates).take s.1.gates.length := by
      have hmin : min s.1.gates.length q.1.gates.length = s.1.gates.length := by
        rw [hqlen, a2len, a1len]; omega
      rw [← a3take, List.take_take, hmin]
    rw [h1, hqgates]
    have h2 : (cmp.1.gates ++ [(⟨[cmp.2.2], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩ : Gate)]).take s.1.gates.length =
        cmp.1.gates.take s.1.gates.length := by
      rw [List.take_append_of_le_length]
      rw [a2len, a1len]; omega
    rw [h2]
    have h3 : cmp.1.gates.take s.1.gates.length = add.1.gates.take s.1.gates.length := by
      have hmin2 : min s.1.gates.length add.1.gates.length = s.1.gates.length := by
        rw [a1len]; omega
      rw [← a2take, List.take_take, hmin2]
    rw [h3, a1take]
  · simp

-- residueTemplate loop invariant: general form over arbitrary index list
theorem res_loop_gen (weights : List ℕ) (K zero one : ℕ) (xs : List ℕ)
    (X0 : Functional) (rho0 : List ℕ) (q0 : IntLinear)
    (hrho : rho0.length = residueBits K) :
    ∃ (X1 : Functional) (rho1 : List ℕ) (q1 : IntLinear),
      (forIn xs (X0, rho0, q0)
        (fun i s => (pure (ForInStep.yield (resStep weights K zero one i s)) : Id (ForInStep ResState))))
        = (pure (X1, rho1, q1) : Id ResState) ∧
      X1.gates.length = X0.gates.length + xs.length * (3 * residueBits K + 1) ∧
      X1.fixings.length ≤ X0.fixings.length + 3 * xs.length ∧
      X1.free = X0.free ∧
      X1.choices = X0.choices ∧
      rho1.length = residueBits K ∧
      (∀ j, X0.gates.length ≤ j → j < X1.gates.length →
        (((X1.gates[j]!).inputs.length = 3 ∧ (X1.gates[j]!).outputs = 2 ∧ (X1.gates[j]!).table.length = 2 ^ (X1.gates[j]!).inputs.length) ∨
         ((X1.gates[j]!).inputs.length = 1 ∧ (X1.gates[j]!).outputs = 1 ∧ (X1.gates[j]!).table.length = 2 ^ (X1.gates[j]!).inputs.length))) ∧
      X1.gates.take X0.gates.length = X0.gates ∧
      q1.length = q0.length + 2 * xs.length := by
  induction xs generalizing X0 rho0 q0 with
  | nil =>
    refine ⟨X0, rho0, q0, rfl, by simp only [List.length_nil, Nat.zero_mul, add_zero], by simp only [List.length_nil]; omega, rfl, rfl, hrho, ?_, by simp, by simp only [List.length_nil]; omega⟩
    intro j hj1 hj2; omega
  | cons i xs ih =>
    obtain ⟨hglen, hfix, hfree, hch, hrho1, hsh, htake, hqlen⟩ := resStep_spec weights K zero one i (X0, rho0, q0)
    obtain ⟨X1, rho1, q1, hloop, hglen1, hfix1, hfree1, hch1, hrho1', hsh1, htake1, hqlen1⟩ :=
      ih (X0 := (resStep weights K zero one i (X0, rho0, q0)).1)
        (rho0 := (resStep weights K zero one i (X0, rho0, q0)).2.1)
        (q0 := (resStep weights K zero one i (X0, rho0, q0)).2.2) hrho1
    refine ⟨X1, rho1, q1, ?_, ?_, ?_, ?_, ?_, hrho1', ?_, ?_, ?_⟩
    · simp only [List.forIn_cons]
      exact hloop
    · show X1.gates.length = X0.gates.length + (i :: xs).length * (3 * residueBits K + 1)
      have hgl1 : X1.gates.length = (resStep weights K zero one i (X0, rho0, q0)).1.gates.length + xs.length * (3 * residueBits K + 1) := hglen1
      have hgl2 : (resStep weights K zero one i (X0, rho0, q0)).1.gates.length = X0.gates.length + (3 * residueBits K + 1) := hglen
      rw [hgl1, hgl2]; simp only [List.length_cons]; ring
    · have h1 : (resStep weights K zero one i (X0, rho0, q0)).1.fixings.length ≤ X0.fixings.length + 3 := hfix
      have h2 : X1.fixings.length ≤ (resStep weights K zero one i (X0, rho0, q0)).1.fixings.length + 3 * xs.length := hfix1
      show X1.fixings.length ≤ X0.fixings.length + 3 * (i :: xs).length
      simp only [List.length_cons]; clear hfix hfix1; omega
    · rw [hfree1, hfree]
    · rw [hch1, hch]
    · intro j hj1 hj2
      rcases Nat.lt_or_ge j (X0.gates.length + (3 * residueBits K + 1)) with hjlt | hjge
      · have hstep : (resStep weights K zero one i (X0, rho0, q0)).1.gates.length = X0.gates.length + (3 * residueBits K + 1) := by
          exact hglen
        have e : X1.gates[j]! = (resStep weights K zero one i (X0, rho0, q0)).1.gates[j]! := by
          have h := congrArg (fun xs => xs[j]!) htake1
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
            List.getElem?_take_of_lt (by rw [hstep]; exact hjlt)] at h
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
          exact h
        rw [e]
        exact hsh j hj1 (by rw [hstep]; exact hjlt)
      · have hstep : (resStep weights K zero one i (X0, rho0, q0)).1.gates.length = X0.gates.length + (3 * residueBits K + 1) := by
          exact hglen
        exact hsh1 j (by rw [hstep]; exact hjge) hj2
    · have h1 : X1.gates.take X0.gates.length =
          ((resStep weights K zero one i (X0, rho0, q0)).1.gates).take X0.gates.length := by
        have hmin0 : min X0.gates.length (resStep weights K zero one i (X0, rho0, q0)).1.gates.length = X0.gates.length := by
          rw [Nat.min_eq_left (by have hh : (resStep weights K zero one i (X0, rho0, q0)).1.gates.length = X0.gates.length + (3 * residueBits K + 1) := hglen; omega)]
        have ht : X1.gates.take X0.gates.length =
            (X1.gates.take (resStep weights K zero one i (X0, rho0, q0)).1.gates.length).take X0.gates.length := by
          rw [List.take_take, hmin0]
        rw [ht, htake1]
      rw [h1, htake]
    · rw [hqlen1, hqlen]; simp; omega

-- residueTemplate unfolded spec
theorem residueTemplate_spec (weights : List ℕ) (K : ℕ) :
    (residueTemplate weights K).model.gates.length =
      2 + weights.length * (3 * residueBits K + 1) ∧
    (residueTemplate weights K).model.fixings.length ≤ 3 * weights.length ∧
    (residueTemplate weights K).model.free = weights.length ∧
    (residueTemplate weights K).model.choices = [] ∧
    (residueTemplate weights K).digits.length = residueBits K ∧
    (∀ j, j < (residueTemplate weights K).model.gates.length →
      ((residueTemplate weights K).model.gates[j]!).size ≤ 10 ∧
      ((residueTemplate weights K).model.gates[j]!).inputs.length ≤ 3 ∧
      ((residueTemplate weights K).model.gates[j]!).outputs ≤ 2 ∧
      ((residueTemplate weights K).model.gates[j]!).table.length =
        2 ^ ((residueTemplate weights K).model.gates[j]!).inputs.length) := by
  have hbody : ∀ (i : ℕ) (s : ResState),
      (let a := weights[i]!;
       let add := arithmetic s.1 (residueBits K) s.2.1 i (a % K)
         (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]! false true;
       let cmp := arithmetic add.1 (residueBits K) add.2.1
         (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).2[0]! K
         (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]! true false;
       let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)]);
       let sub := arithmetic q.1 (residueBits K) add.2.1 q.2[0]! K
         (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]! true true;
       (sub.1, sub.2.1, s.2.2 ++ [(i, ((a / K : ℕ) : ℤ)), (q.2[0]!, 1)]))
      = resStep weights K
          (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]!
          (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).2[0]!
          i s := by
    intro i s; rfl
  obtain ⟨X1, rho1, q1, hloop, hglen, hfix, hfree, hch, hrho, hsh, htake, hqlen⟩ :=
    res_loop_gen weights K
      (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]!
      (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).2[0]!
      (List.range weights.length)
      (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).1
      (List.replicate (residueBits K) (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]!)
      [] (by simp)
  have hX0len : (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).1.gates.length = 2 := by
    simp [pushGate]
  have hX0free : (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).1.free = weights.length := rfl
  have hX0ch : (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).1.choices = [] := rfl
  have hX0gates : (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).1.gates =
      [⟨[], 1, truthTable 0 (fun _ => [false])⟩, ⟨[], 1, truthTable 0 (fun _ => [true])⟩] := rfl
  have heq : residueTemplate weights K = ⟨X1, rho1, q1⟩ := by
    unfold residueTemplate
    simp only [Id.run]
    rw [show (fun i __s => pure (ForInStep.yield
      (let a := weights[i]!;
       let add := arithmetic __s.1 (residueBits K) __s.2.1 i (a % K)
         (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]! false true;
       let cmp := arithmetic add.1 (residueBits K) add.2.1
         (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).2[0]! K
         (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]! true false;
       let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)]);
       let sub := arithmetic q.1 (residueBits K) add.2.1 q.2[0]! K
         (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]! true true;
       (sub.1, sub.2.1, __s.2.2 ++ [(i, ((a / K : ℕ) : ℤ)), (q.2[0]!, 1)])))) =
      (fun i s => (pure (ForInStep.yield (resStep weights K
          (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).2[0]!
          (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).2[0]!
          i s)) : Id (ForInStep ResState))) from funext fun i => funext fun s => by rw [hbody i s]]
    rw [hloop]
    rfl
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, hrho, ?_⟩
  · show X1.gates.length = 2 + weights.length * (3 * residueBits K + 1)
    rw [hglen, hX0len]; simp
  · show X1.fixings.length ≤ 3 * weights.length
    have hf0 : (pushGate (pushGate ⟨weights.length, [], [], []⟩ [] 1 (fun _ => [false])).1 [] 1 (fun _ => [true])).1.fixings.length = 0 := rfl
    rw [hf0] at hfix; simp at hfix ⊢; omega
  · show X1.free = weights.length
    rw [hfree, hX0free]
  · show X1.choices = []
    rw [hch, hX0ch]
  · intro j hj
    show (X1.gates[j]!).size ≤ 10 ∧ (X1.gates[j]!).inputs.length ≤ 3 ∧
      (X1.gates[j]!).outputs ≤ 2 ∧ (X1.gates[j]!).table.length = 2 ^ (X1.gates[j]!).inputs.length
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have htake2 : X1.gates.take 2 =
          [⟨[], 1, truthTable 0 (fun _ => [false])⟩, ⟨[], 1, truthTable 0 (fun _ => [true])⟩] := by
        have ht := htake; rw [hX0len] at ht; rw [ht, hX0gates]
      have hget : X1.gates[j]! = ([⟨[], 1, truthTable 0 (fun _ => [false])⟩, ⟨[], 1, truthTable 0 (fun _ => [true])⟩] : List Gate)[j]! := by
        have h := congrArg (fun xs => xs[j]!) htake2
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj2] at h
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
        exact h
      rw [hget]
      interval_cases j <;> simp [Gate.size, truthTable]
    · have hnew := hsh j (by rw [hX0len]; exact hj2) hj
      rcases hnew with ⟨h3, h2, ht⟩ | ⟨h1, h1', ht⟩
      · exact ⟨by simp only [Gate.size, List.getElem!_eq_getElem?_getD] at h2 h3 ⊢; simp [h2, h3], by omega, by omega, ht⟩
      · exact ⟨by simp only [Gate.size, List.getElem!_eq_getElem?_getD] at h1 h1' ⊢; simp [h1, h1'], by omega, by omega, ht⟩

theorem extendResidue_spec (X : Functional) (u weights : List ℕ) (K : ℕ) :
    (extendResidue X u weights K).model.gates.length =
      X.gates.length + ((residueTemplate weights K).model.gates.length) ∧
    (extendResidue X u weights K).model.fixings.length =
      X.fixings.length + (residueTemplate weights K).model.fixings.length ∧
    (extendResidue X u weights K).model.free = X.free ∧
    (extendResidue X u weights K).model.choices = X.choices ∧
    (extendResidue X u weights K).digits.length = (residueTemplate weights K).digits.length ∧
    (∀ j, X.gates.length ≤ j → j < (extendResidue X u weights K).model.gates.length →
      ((extendResidue X u weights K).model.gates[j]!).size =
        ((residueTemplate weights K).model.gates[j - X.gates.length]!).size ∧
      ((extendResidue X u weights K).model.gates[j]!).inputs.length =
        ((residueTemplate weights K).model.gates[j - X.gates.length]!).inputs.length ∧
      ((extendResidue X u weights K).model.gates[j]!).outputs =
        ((residueTemplate weights K).model.gates[j - X.gates.length]!).outputs ∧
      ((extendResidue X u weights K).model.gates[j]!).table.length =
        ((residueTemplate weights K).model.gates[j - X.gates.length]!).table.length) ∧
    (extendResidue X u weights K).model.gates.take X.gates.length = X.gates := by
  set rename := fun j => if j < weights.length then u.getD j 0 else X.dim + (j - weights.length) with hren
  set gates := (residueTemplate weights K).model.gates.map (fun g => {g with inputs := g.inputs.map rename}) with hgates
  have e : ∀ j, X.gates.length ≤ j →
      (X.gates ++ gates)[j]! = gates[j - X.gates.length]! := by
    intro j hj
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_right hj]
  have e2 : ∀ j, j < gates.length →
      gates[j]! = { (residueTemplate weights K).model.gates[j]! with
        inputs := ((residueTemplate weights K).model.gates[j]!).inputs.map rename } := by
    intro j hj
    rw [hgates]
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases h : (residueTemplate weights K).model.gates[j]? with
    | none =>
      simp only [h, Option.map_none, Option.getD_none]
      have hlen : (residueTemplate weights K).model.gates.length ≤ j := List.getElem?_eq_none_iff.mp h
      have hg2 : gates.length ≤ j := by
        rw [hgates]; simp only [List.length_map]; exact hlen
      omega
    | some g => simp [h]
  have hgate_len : ∀ j, j < gates.length →
      (gates[j]!).inputs.length = ((residueTemplate weights K).model.gates[j]!).inputs.length := by
    intro j hj; rw [e2 j hj]; simp only [List.length_map]
  have hgate_out : ∀ j, j < gates.length →
      (gates[j]!).outputs = ((residueTemplate weights K).model.gates[j]!).outputs := by
    intro j hj; rw [e2 j hj]
  have hgate_tab : ∀ j, j < gates.length →
      (gates[j]!).table.length = ((residueTemplate weights K).model.gates[j]!).table.length := by
    intro j hj; rw [e2 j hj]
  unfold extendResidue
  simp only []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hgates]
  · simp
  · simp
  · simp
  · simp
  intro j hj1 hj2
  rw [e j hj1]
  have hjg : j - X.gates.length < gates.length := by
    have : gates.length = (residueTemplate weights K).model.gates.length := by simp [hgates]
    simp at hj2 ⊢; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Gate.size, hgate_len _ hjg, hgate_out _ hjg]
  · exact hgate_len _ hjg
  · exact hgate_out _ hjg
  · exact hgate_tab _ hjg
  · simp

theorem fix_loop_gen {ι : Type} (us : List ι) (pair : ι → ℕ × Bool) (X0 : Functional) :
    ∃ X1 : Functional,
      (forIn us X0 (fun u s => (pure (ForInStep.yield (fixOutput s (pair u).1 (pair u).2)) : Id (ForInStep Functional))))
        = (pure X1 : Id Functional) ∧
      X1.gates = X0.gates ∧
      X1.fixings.length = X0.fixings.length + us.length ∧
      X1.free = X0.free ∧
      X1.choices = X0.choices := by
  induction us generalizing X0 with
  | nil => exact ⟨X0, rfl, rfl, by simp, rfl, rfl⟩
  | cons u us ih =>
    obtain ⟨X1, hloop, hg, hf, hfree, hch⟩ := ih (X0 := fixOutput X0 (pair u).1 (pair u).2)
    refine ⟨X1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.forIn_cons]
      exact hloop
    · rw [hg]; rfl
    · rw [hf]
      have : (fixOutput X0 (pair u).1 (pair u).2).fixings.length = X0.fixings.length + 1 := by
        simp [fixOutput]
      rw [this]; simp; omega
    · rw [hfree]; rfl
    · rw [hch]; rfl

-- Stage-2 step: extendResidue + fixings over digits.drop h
abbrev GateBound (X : Functional) : Prop :=
  ∀ j, j < X.gates.length →
    (X.gates[j]!).size ≤ 10 ∧ (X.gates[j]!).inputs.length ≤ 3 ∧
    (X.gates[j]!).outputs ≤ 2 ∧ (X.gates[j]!).table.length = 2 ^ (X.gates[j]!).inputs.length

theorem GateBound_step {X0 X1 T : Functional}
    (hX : GateBound X0) (hT : GateBound T)
    (hlen : X1.gates.length = X0.gates.length + T.gates.length)
    (htake : X1.gates.take X0.gates.length = X0.gates)
    (hshape : ∀ j, X0.gates.length ≤ j → j < X1.gates.length →
      (X1.gates[j]!).size = (T.gates[j - X0.gates.length]!).size ∧
      (X1.gates[j]!).inputs.length = (T.gates[j - X0.gates.length]!).inputs.length ∧
      (X1.gates[j]!).outputs = (T.gates[j - X0.gates.length]!).outputs ∧
      (X1.gates[j]!).table.length = (T.gates[j - X0.gates.length]!).table.length) :
    GateBound X1 := by
  intro j hj
  by_cases hjX : j < X0.gates.length
  · have e : X1.gates[j]! = X0.gates[j]! := by
      have h := congrArg (fun xs => xs[j]!) htake
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_take_of_lt hjX] at h
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
      exact h
    rw [e]; exact hX j hjX
  · have hjT : j - X0.gates.length < T.gates.length := by omega
    have h := hT (j - X0.gates.length) hjT
    obtain ⟨hs, hi, ho, ht⟩ := hshape j (by omega) hj
    rw [hs, hi, ho, ht]
    exact h

def fixAll (X : Functional) (us : List (ℕ × Bool)) : Functional :=
  us.foldl (fun X p => fixOutput X p.1 p.2) X

theorem fixAll_spec (X : Functional) (us : List (ℕ × Bool)) :
    (fixAll X us).gates = X.gates ∧
    (fixAll X us).fixings.length = X.fixings.length + us.length ∧
    (fixAll X us).free = X.free ∧
    (fixAll X us).choices = X.choices := by
  induction us generalizing X with
  | nil => exact ⟨rfl, by simp [fixAll], rfl, rfl⟩
  | cons p us ih =>
    have h1 : fixAll X (p :: us) = fixAll (fixOutput X p.1 p.2) us := rfl
    rw [h1]
    obtain ⟨hg, hf, hfree, hch⟩ := ih (X := fixOutput X p.1 p.2)
    refine ⟨by rw [hg]; rfl, ?_, by rw [hfree]; rfl, by rw [hch]; rfl⟩
    have hf1 : (fixOutput X p.1 p.2).fixings.length = X.fixings.length + 1 := by simp [fixOutput]
    rw [hf, hf1]; simp; omega

theorem forIn_fixAll {ι : Type} (us : List ι) (pair : ι → ℕ × Bool) (X : Functional) :
    (forIn us X (fun u s => (pure (ForInStep.yield (fixOutput s (pair u).1 (pair u).2)) : Id (ForInStep Functional))))
      = (pure (fixAll X (us.map pair)) : Id Functional) := by
  induction us generalizing X with
  | nil => rfl
  | cons u us ih =>
    simp only [List.forIn_cons, List.map_cons]
    change (forIn us (fixOutput X (pair u).1 (pair u).2)
      (fun u s => (pure (ForInStep.yield (fixOutput s (pair u).1 (pair u).2)) : Id (ForInStep Functional)))) =
      (pure (fixAll (fixOutput X (pair u).1 (pair u).2) (List.map pair us)) : Id Functional)
    exact ih (X := fixOutput X (pair u).1 (pair u).2)

theorem stage2_step_spec (a : Params) (i : ℕ) (X0 : Functional) :
    ∃ X1 : Functional,
      (Id.run do
        let z := extendResidue X0 (a.freeInputs i) a.freeWeights a.prod
        let mut X := z.model
        for u in z.digits.drop a.h do
          X := fixOutput X u false
        pure X) = X1 ∧
      X1.gates.length = X0.gates.length + (residueTemplate a.freeWeights a.prod).model.gates.length ∧
      X1.fixings.length = (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model.fixings.length +
        ((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).length ∧
      X1.free = X0.free ∧ X1.choices = X0.choices ∧
      X1.gates.take X0.gates.length = X0.gates ∧
      (∀ j, X0.gates.length ≤ j → j < X1.gates.length →
        (X1.gates[j]!).size = ((residueTemplate a.freeWeights a.prod).model.gates[j - X0.gates.length]!).size ∧
        (X1.gates[j]!).inputs.length = ((residueTemplate a.freeWeights a.prod).model.gates[j - X0.gates.length]!).inputs.length ∧
        (X1.gates[j]!).outputs = ((residueTemplate a.freeWeights a.prod).model.gates[j - X0.gates.length]!).outputs ∧
        (X1.gates[j]!).table.length = ((residueTemplate a.freeWeights a.prod).model.gates[j - X0.gates.length]!).table.length) := by
  obtain ⟨hgl, hfixl, hfree, hch, hdigl, hshape, htake⟩ :=
    extendResidue_spec X0 (a.freeInputs i) a.freeWeights a.prod
  refine ⟨fixAll (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Id.run]
    have hloop := forIn_fixAll ((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h)
      (fun u => (u, false)) (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
    rw [show (fun u s => pure (ForInStep.yield (fixOutput s u false))) =
      (fun u s => (pure (ForInStep.yield (fixOutput s ((fun u => (u, false)) u).1 ((fun u => (u, false)) u).2)) : Id (ForInStep Functional))) from rfl]
    exact congrArg Id.run hloop
  · obtain ⟨hg, _, _, _⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
    rw [hg]; exact hgl
  · obtain ⟨_, hf, _, _⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
    rw [hf]; simp
  · obtain ⟨_, _, hfree2, _⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
    rw [hfree2]; exact hfree
  · obtain ⟨_, _, _, hch2⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
    rw [hch2]; exact hch
  · obtain ⟨hg, _, _, _⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
    rw [hg]; exact htake
  · intro j hj1 hj2
    obtain ⟨hg, _, _, _⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
      (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
    have e : (fixAll (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
        (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))).gates[j]! =
        (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model.gates[j]! := by
      rw [hg]
    rw [e]
    exact hshape j hj1 (by
      obtain ⟨hg2, _, _, _⟩ := fixAll_spec (extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).model
        (((extendResidue X0 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h).map (fun u => (u, false)))
      rw [hg2] at hj2; exact hj2)

theorem stage3_step_spec (a : Params) (ins : List ℕ) (r : Fin a.r) (X0 : Functional) :
    ∃ X1 : Functional,
      (Id.run do
        let weights := (List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat
        let w := extendResidue X0 ins weights a.D
        let mut X := w.model
        for l in List.range w.digits.length do
          X := fixOutput X w.digits[l]! (Nat.testBit (a.d r).toNat l)
        pure X) = X1 ∧
      X1.gates.length = X0.gates.length + (residueTemplate ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model.gates.length ∧
      X1.fixings.length = (extendResidue X0 ins ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model.fixings.length +
        (residueTemplate ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits.length ∧
      X1.free = X0.free ∧ X1.choices = X0.choices ∧
      X1.gates.take X0.gates.length = X0.gates ∧
      (∀ j, X0.gates.length ≤ j → j < X1.gates.length →
        (X1.gates[j]!).size = ((residueTemplate ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model.gates[j - X0.gates.length]!).size ∧
        (X1.gates[j]!).inputs.length = ((residueTemplate ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model.gates[j - X0.gates.length]!).inputs.length ∧
        (X1.gates[j]!).outputs = ((residueTemplate ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model.gates[j - X0.gates.length]!).outputs ∧
        (X1.gates[j]!).table.length = ((residueTemplate ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model.gates[j - X0.gates.length]!).table.length) := by
  set weights := (List.finRange a.m).flatMap fun i =>
    (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat with hw
  obtain ⟨hgl, hfixl, hfree, hch, hdigl, hshape, htake⟩ :=
    extendResidue_spec X0 ins weights a.D
  refine ⟨fixAll (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Id.run]
    have hloop := forIn_fixAll (List.range (extendResidue X0 ins weights a.D).digits.length)
      (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l))
      (extendResidue X0 ins weights a.D).model
    exact congrArg Id.run hloop
  · obtain ⟨hg, _, _, _⟩ := fixAll_spec (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))
    rw [hg]; exact hgl
  · obtain ⟨_, hf, _, _⟩ := fixAll_spec (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))
    rw [hf, hdigl]; simp [hw]
  · obtain ⟨_, _, hfree2, _⟩ := fixAll_spec (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))
    rw [hfree2]; exact hfree
  · obtain ⟨_, _, _, hch2⟩ := fixAll_spec (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))
    rw [hch2]; exact hch
  · obtain ⟨hg, _, _, _⟩ := fixAll_spec (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))
    rw [hg]; exact htake
  · intro j hj1 hj2
    obtain ⟨hg, _, _, _⟩ := fixAll_spec (extendResidue X0 ins weights a.D).model
      ((List.range (extendResidue X0 ins weights a.D).digits.length).map
        (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))
    have e : (fixAll (extendResidue X0 ins weights a.D).model
        ((List.range (extendResidue X0 ins weights a.D).digits.length).map
          (fun l => ((extendResidue X0 ins weights a.D).digits[l]!, Nat.testBit (a.d r).toNat l)))).gates[j]! =
        (extendResidue X0 ins weights a.D).model.gates[j]! := by
      rw [hg]
    rw [e]
    exact hshape j hj1 (by rw [hg] at hj2; exact hj2)

theorem outer2_gen (a : Params) (xs : List ℕ) (X0 : Functional)
    (rho0 : List (List ℕ)) (kappa0 : List IntLinear) (hX0 : GateBound X0)
    (hrho0 : ∀ j, j < rho0.length → (rho0[j]!).length = residueBits a.prod) :
    ∃ (X1 : Functional) (rho1 : List (List ℕ)) (kappa1 : List IntLinear),
      (forIn xs (X0, rho0, kappa0) (fun (i : ℕ) (s : Functional × List (List ℕ) × List IntLinear) => (pure (ForInStep.yield
        (let z := extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod
         (fixAll z.model ((z.digits.drop a.h).map fun u => (u, false)),
          s.2.1 ++ [z.digits], s.2.2 ++ [z.quotient]))) : Id (ForInStep (Functional × List (List ℕ) × List IntLinear)))))
        = (pure (X1, rho1, kappa1) : Id (Functional × List (List ℕ) × List IntLinear)) ∧
      X1.gates.length = X0.gates.length + xs.length * (residueTemplate a.freeWeights a.prod).model.gates.length ∧
      X1.fixings.length ≤ X0.fixings.length + xs.length *
        ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod) ∧
      X1.free = X0.free ∧ X1.choices = X0.choices ∧
      GateBound X1 ∧
      rho1.length = rho0.length + xs.length ∧
      kappa1.length = kappa0.length + xs.length ∧
      (∀ j, j < rho1.length → (rho1[j]!).length = residueBits a.prod) := by
  induction xs generalizing X0 rho0 kappa0 with
  | nil =>
    refine ⟨X0, rho0, kappa0, rfl, by simp, by simp, rfl, rfl, hX0, by simp, by simp, hrho0⟩
  | cons i xs ih =>
    obtain ⟨hTlen, hTfix, _, _, hTdig, hTshape⟩ := residueTemplate_spec a.freeWeights a.prod
    obtain ⟨hgl, hfixl, hfree, hch, hdigl, hshape, htake⟩ :=
      extendResidue_spec X0 (a.freeInputs i) a.freeWeights a.prod
    -- the step's X after extend+fix: use stage2_step_spec's existence form via fixAll directly
    set Z := extendResidue X0 (a.freeInputs i) a.freeWeights a.prod with hZ
    set Xmid := fixAll Z.model ((Z.digits.drop a.h).map fun u => (u, false)) with hXmid
    obtain ⟨hgFix, hfFix, hfreeFix, hchFix⟩ := fixAll_spec Z.model ((Z.digits.drop a.h).map fun u => (u, false))
    obtain ⟨X1, rho1, kappa1, hloop, hglen1, hfix1, hfree1, hch1, hgb1, hrlen1, hklen1, hrho1⟩ :=
      ih (X0 := Xmid) (rho0 := rho0 ++ [Z.digits]) (kappa0 := kappa0 ++ [Z.quotient])
        (by
          refine GateBound_step (T := (residueTemplate a.freeWeights a.prod).model) hX0 ?_ ?_ ?_ ?_
          · intro j hj
            obtain ⟨_, _, _, _, _, hsp⟩ := residueTemplate_spec a.freeWeights a.prod
            exact hsp j hj
          · rw [hgFix]; exact hgl
          · rw [hgFix]; exact htake
          · intro j hj1 hj2
            have e : Xmid.gates[j]! = Z.model.gates[j]! := by rw [hgFix]
            rw [e]; exact hshape j hj1 (by rw [hgFix] at hj2; exact hj2))
        (by
          intro j hj
          simp only [List.length_append, List.length_singleton] at hj ⊢
          rcases Nat.lt_or_ge j rho0.length with hjr | hjr
          · have e : (rho0 ++ [Z.digits])[j]! = rho0[j]! := by
              rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hjr]
            rw [e]; exact hrho0 j hjr
          · have hjeq : j = rho0.length := by omega
            subst hjeq
            have e : (rho0 ++ [Z.digits])[rho0.length]! = Z.digits := by simp
            rw [e, hdigl]; exact hTdig)
    refine ⟨X1, rho1, kappa1, ?_, ?_, ?_, ?_, ?_, hgb1, ?_, ?_, hrho1⟩
    · simp only [List.forIn_cons]
      exact hloop
    · rw [hglen1, hgFix, hgl]; simp; ring
    · have hdrop : ((Z.digits.drop a.h).map fun u => (u, false)).length ≤ residueBits a.prod := by
        simp only [List.length_map]
        have h1 : Z.digits.length = residueBits a.prod := by
          rw [hdigl]; exact hTdig
        have h2 : (Z.digits.drop a.h).length ≤ Z.digits.length := List.Sublist.length_le (List.drop_sublist a.h Z.digits)
        omega
      have hfmid : Xmid.fixings.length ≤ X0.fixings.length +
          ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod) := by
        rw [hfFix]
        have hmaplen : ((Z.digits.drop a.h).map fun u => (u, false)).length = (Z.digits.drop a.h).length := by simp
        omega
      simp only [List.length_cons, Nat.succ_mul]
      calc X1.fixings.length ≤ Xmid.fixings.length + xs.length *
            ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod) := hfix1
        _ ≤ (X0.fixings.length + ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod)) +
            xs.length * ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod) := by omega
        _ = X0.fixings.length + (xs.length * ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod) +
            ((residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod)) := by ring
    · rw [hfree1, hfreeFix, hfree]
    · rw [hch1, hchFix, hch]
    · show rho1.length = rho0.length + (i :: xs).length
      rw [hrlen1]; simp; omega
    · show kappa1.length = kappa0.length + (i :: xs).length
      rw [hklen1]; simp; omega

theorem weights3_length (a : Params) (r : Fin a.r) :
    ((List.finRange a.m).flatMap fun i =>
      (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat).length = a.m * a.h := by
  simp only [List.length_flatMap, List.length_map, List.length_range]
  rw [show (List.map (fun _ => a.h) (List.finRange a.m)) = List.replicate a.m a.h from by
    rw [List.map_const', List.length_finRange]]
  simp

theorem outer3_gen (a : Params) (ins : List ℕ) (xs : List (Fin a.r)) (X0 : Functional)
    (hX0 : GateBound X0) :
    ∃ X1 : Functional,
      (forIn xs X0 (fun (r : Fin a.r) (s : Functional) => (pure (ForInStep.yield
        (fixAll (extendResidue s ins ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model
          ((List.range (extendResidue s ins ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits.length).map
            (fun l => ((extendResidue s ins ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits[l]!,
          Nat.testBit (a.d r).toNat l)))) : Id (ForInStep Functional))))
        = (pure X1 : Id Functional) ∧
      X1.gates.length = X0.gates.length + xs.length *
        (2 + (a.m * a.h) * (3 * residueBits a.D + 1)) ∧
      X1.fixings.length ≤ X0.fixings.length + xs.length *
        (3 * (a.m * a.h) + residueBits a.D) ∧
      X1.free = X0.free ∧ X1.choices = X0.choices ∧
      GateBound X1 ∧
      X1.gates.take X0.gates.length = X0.gates ∧
      (∀ j, X0.gates.length ≤ j → j < X1.gates.length →
        (X1.gates[j]!).size ≤ 10)) := by
  induction xs generalizing X0 with
  | nil =>
    refine ⟨X0, rfl, by simp, by simp, rfl, rfl, hX0, List.take_length, ?_⟩
    intro j hj1 hj2; omega
  | cons r xs ih =>
    set wr := (List.finRange a.m).flatMap fun i =>
      (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat with hwr
    have hwrlen : wr.length = a.m * a.h := weights3_length a r
    obtain ⟨hTlen, hTfix, _, _, hTdig, hTshape⟩ := residueTemplate_spec wr a.D
    obtain ⟨hgl, hfixl, hfree, hch, hdigl, hshape, htake⟩ := extendResidue_spec X0 ins wr a.D
    set Z := extendResidue X0 ins wr a.D with hZ
    set Xmid := fixAll Z.model
      ((List.range Z.digits.length).map (fun l => (Z.digits[l]!, Nat.testBit (a.d r).toNat l))) with hXmid
    obtain ⟨hgFix, hfFix, hfreeFix, hchFix⟩ := fixAll_spec Z.model
      ((List.range Z.digits.length).map (fun l => (Z.digits[l]!, Nat.testBit (a.d r).toNat l)))
    obtain ⟨X1, hloop, hglen1, hfix1, hfree1, hch1, hgb1, htake1, hsize1⟩ :=
      ih (X0 := Xmid)
        (by
          refine GateBound_step (T := (residueTemplate wr a.D).model) hX0 ?_ ?_ ?_ ?_
          · intro j hj; exact hTshape j hj
          · rw [hgFix]; exact hgl
          · rw [hgFix]; exact htake
          · intro j hj1 hj2
            have e : Xmid.gates[j]! = Z.model.gates[j]! := by rw [hgFix]
            rw [e]; exact hshape j hj1 (by rw [hgFix] at hj2; exact hj2))
    refine ⟨X1, ?_, ?_, ?_, ?_, ?_, hgb1, ?_, ?_⟩
    · simp only [List.forIn_cons]
      exact hloop
    · have hmidlen : Xmid.gates.length = X0.gates.length +
          (2 + (a.m * a.h) * (3 * residueBits a.D + 1)) := by
        rw [hgFix, hgl, hTlen, hwrlen]
      simp only [List.length_cons]
      calc X1.gates.length = Xmid.gates.length + xs.length *
            (2 + (a.m * a.h) * (3 * residueBits a.D + 1)) := hglen1
        _ = X0.gates.length + (xs.length + 1) * (2 + (a.m * a.h) * (3 * residueBits a.D + 1)) := by
            rw [hmidlen]; ring
    · have hfmid : Xmid.fixings.length ≤ X0.fixings.length + (3 * (a.m * a.h) + residueBits a.D) := by
        rw [hfFix, hfixl]
        have hmaplen : ((List.range Z.digits.length).map (fun l => (Z.digits[l]!, Nat.testBit (a.d r).toNat l))).length
            = residueBits a.D := by
          simp [hdigl, hTdig]
        rw [hmaplen]
        have hfixl2 : Z.model.fixings.length = X0.fixings.length + (residueTemplate wr a.D).model.fixings.length := hfixl
        omega
      have hgoal : X1.fixings.length ≤ X0.fixings.length + (xs.length + 1) * (3 * (a.m * a.h) + residueBits a.D) := by
        have h2 : (xs.length + 1) * (3 * (a.m * a.h) + residueBits a.D) =
            xs.length * (3 * (a.m * a.h) + residueBits a.D) + (3 * (a.m * a.h) + residueBits a.D) := by ring
        rw [h2]
        omega
      exact hgoal
    · rw [hfree1, hfreeFix, hfree]
    · rw [hch1, hchFix, hch]
    · have ht : X1.gates.take X0.gates.length =
          (X1.gates.take Xmid.gates.length).take X0.gates.length := by
        rw [List.take_take]
        have hmin : min X0.gates.length Xmid.gates.length = X0.gates.length := by
          have hlen2 : Xmid.gates.length = X0.gates.length + (2 + wr.length * (3 * residueBits a.D + 1)) := by
            rw [hgFix, hgl, hTlen]
          omega
        rw [hmin]
      rw [ht, htake1, hgFix, htake]
    · have hgbmid : GateBound Xmid := by
        refine GateBound_step (T := (residueTemplate wr a.D).model) hX0 ?_ ?_ ?_ ?_
        · intro j hj; exact hTshape j hj
        · rw [hgFix]; exact hgl
        · rw [hgFix]; exact htake
        · intro j hj1' hj2'
          have e2 : Xmid.gates[j]! = Z.model.gates[j]! := by rw [hgFix]
          rw [e2]; exact hshape j hj1' (by rw [hgFix] at hj2'; exact hj2')
      intro j hj1 hj2
      rcases Nat.lt_or_ge j Xmid.gates.length with hjlt | hjge
      · have e : X1.gates[j]! = Xmid.gates[j]! := by
          have h := congrArg (fun xs => xs[j]!) htake1
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
            List.getElem?_take_of_lt hjlt] at h
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
          exact h
        rw [e]; exact (hgbmid j hjlt).1
      · exact hsize1 j hjge hj2

theorem map_range_getElem_sum (l : List ℕ) :
    (List.map (fun a_1 => l[a_1]!) (List.range l.length)).sum = l.sum := by
  have h : (List.map (fun a_1 => l[a_1]!) (List.range l.length)) = l := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hj : j < l.length := hj2
      rw [List.getElem_map, List.getElem_range (by simpa using hj)]
      have e : (l[j]! : ℕ) = l[j] := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rfl
      rw [e]
  rw [h]

theorem freeWeights_length (a : Params) : a.freeWeights.length = a.p.sum := by
  unfold Params.freeWeights
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  exact map_range_getElem_sum a.p

theorem residueSystem_spec (a : Params) (ha : a.Valid) :
    (residueSystem a).model.gates.length =
      a.m * (2 + a.p.sum * (3 * residueBits a.prod + 1)) +
      a.r * (2 + (a.m * a.h) * (3 * residueBits a.D + 1)) ∧
    (residueSystem a).model.fixings.length ≤
      a.m * (3 * a.p.sum + residueBits a.prod) +
      a.r * (3 * (a.m * a.h) + residueBits a.D) ∧
    (residueSystem a).model.free = a.m * a.p.sum ∧
    (residueSystem a).model.choices =
      (List.range a.m).flatMap (fun i =>
        (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)) ∧
    GateBound (residueSystem a).model := by
  have hX0 : GateBound (⟨a.m * a.p.sum,
      (List.range a.m).flatMap (fun i =>
        (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)),
      [], []⟩ : Functional) := by
    intro j hj; simp at hj
  obtain ⟨X2, rho2, kappa2, hloop2, hglen2, hfix2, hfree2, hch2, hgb2, hrlen2, hklen2, hrho2⟩ :=
    outer2_gen a (List.range a.m) ⟨a.m * a.p.sum,
      (List.range a.m).flatMap (fun i =>
        (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)),
      [], []⟩ [] [] hX0 (by simp)
  have hstage2 : residueStageTwo a = ⟨X2, rho2, kappa2⟩ := by
    unfold residueStageTwo
    simp only [Id.run]
    rw [show (fun (i : ℕ) (__s : Functional × List (List ℕ) × List IntLinear) => do
        let z := extendResidue __s.1 (a.freeInputs i) a.freeWeights a.prod
        let mut X := z.model
        for u in z.digits.drop a.h do
          X := fixOutput X u false
        pure (ForInStep.yield (X, __s.2.1 ++ [z.digits], __s.2.2 ++ [z.quotient]))) =
      (fun (i : ℕ) (s : Functional × List (List ℕ) × List IntLinear) => (pure (ForInStep.yield
        (let z := extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod
         (fixAll z.model ((z.digits.drop a.h).map fun u => (u, false)),
          s.2.1 ++ [z.digits], s.2.2 ++ [z.quotient]))) : Id (ForInStep (Functional × List (List ℕ) × List IntLinear)))) from
      funext fun (i : ℕ) => funext fun (s : Functional × List (List ℕ) × List IntLinear) => by
        have hfix := forIn_fixAll ((extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod).digits.drop a.h)
          (fun u => (u, false)) (extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod).model
        simp only [Id.run] at hfix ⊢
        rw [hfix]
        rfl]
    rw [hloop2]
    rfl
  obtain ⟨X3, hloop3, hglen3, hfix3, hfree3, hch3, hgb3, htake3, hsize3⟩ :=
    outer3_gen a ((List.range a.m).flatMap fun i =>
      (List.range a.h).map fun l => (rho2[i]!).getD l 0) (List.finRange a.r) X2 hgb2
  have heq : residueSystem a = ⟨X3, rho2, kappa2⟩ := by
    have hbody : ∀ (r : Fin a.r) (s : Functional),
        (do
          let w := extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D
          let mut X := w.model
          for l in List.range w.digits.length do
            X := fixOutput X w.digits[l]! (Nat.testBit (a.d r).toNat l)
          pure (ForInStep.yield X)) =
        (pure (ForInStep.yield
          (fixAll (extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model
            ((List.range (extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits.length).map
              (fun l => ((extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits[l]!,
            Nat.testBit (a.d r).toNat l))))) : Id (ForInStep Functional)) := by
      intro r s
      have hfix := forIn_fixAll (List.range (extendResidue s ((List.range a.m).flatMap fun i =>
          (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits.length)
          (fun l => ((extendResidue s ((List.range a.m).flatMap fun i =>
          (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits[l]!,
          Nat.testBit (a.d r).toNat l))
          (extendResidue s ((List.range a.m).flatMap fun i =>
          (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
          (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model
      simp only [Id.run] at hfix ⊢
      rw [hfix]
      rfl
    unfold residueSystem
    simp only [Id.run]
    rw [hstage2]
    have hlam : (fun (r : Fin a.r) (s : Functional) => ((do
          let w := extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D
          let mut X := w.model
          for l in List.range w.digits.length do
            X := fixOutput X w.digits[l]! (Nat.testBit (a.d r).toNat l)
          pure (ForInStep.yield X)) : Id (ForInStep Functional))) =
      (fun (r : Fin a.r) (s : Functional) => (pure (ForInStep.yield
          (fixAll (extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).model
            ((List.range (extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits.length).map
              (fun l => ((extendResidue s ((List.range a.m).flatMap fun i =>
            (List.range a.h).map fun l => (rho2[i]!).getD l 0) ((List.finRange a.m).flatMap fun i =>
            (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat) a.D).digits[l]!,
            Nat.testBit (a.d r).toNat l))))) : Id (ForInStep Functional))) :=
      funext fun r => funext fun s => hbody r s
    rw [hlam, hloop3]
    rfl
  have hTlen2 : (residueTemplate a.freeWeights a.prod).model.gates.length =
      2 + a.p.sum * (3 * residueBits a.prod + 1) := by
    have h := (residueTemplate_spec a.freeWeights a.prod).1
    rw [freeWeights_length a] at h
    exact h
  have hTfix2 : (residueTemplate a.freeWeights a.prod).model.fixings.length ≤ 3 * a.p.sum := by
    have h := (residueTemplate_spec a.freeWeights a.prod).2.1
    rw [freeWeights_length a] at h
    exact h
  rw [heq]
  have hg2 : X2.gates.length = a.m * (2 + a.p.sum * (3 * residueBits a.prod + 1)) := by
    rw [hglen2, hTlen2]; simp
  have hf2 : X2.fixings.length ≤ a.m * (3 * a.p.sum + residueBits a.prod) := by
    have h := hfix2
    rw [List.length_range] at h
    have hle : (residueTemplate a.freeWeights a.prod).model.fixings.length + residueBits a.prod ≤
        3 * a.p.sum + residueBits a.prod := by omega
    have hmul := Nat.mul_le_mul_left a.m hle
    have h0 : (⟨a.m * a.p.sum,
      (List.range a.m).flatMap (fun i =>
        (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)),
      [], []⟩ : Functional).fixings.length = 0 := rfl
    rw [h0] at h
    simp only [List.length_range, zero_add] at h
    omega
  refine ⟨?_, ?_, ?_, ?_, hgb3⟩
  · show X3.gates.length = a.m * (2 + a.p.sum * (3 * residueBits a.prod + 1)) +
      a.r * (2 + (a.m * a.h) * (3 * residueBits a.D + 1))
    rw [hglen3, hg2, List.length_finRange]
  · show X3.fixings.length ≤ a.m * (3 * a.p.sum + residueBits a.prod) +
      a.r * (3 * (a.m * a.h) + residueBits a.D)
    have h := hfix3
    simp only [List.length_finRange] at h
    have h2 : X2.fixings.length ≤ a.m * (3 * a.p.sum + residueBits a.prod) := hf2
    omega
  · show X3.free = a.m * a.p.sum
    rw [hfree3, hfree2]
  · show X3.choices = (List.range a.m).flatMap (fun i =>
        (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset))
    rw [hch3, hch2]

theorem forIn_append_rows {ι : Type} (us : List ι) (f : ι → Clause) (init : List Clause) :
    Id.run (forIn us init (fun u s => do pure (ForInStep.yield (s ++ [f u])))) =
      init ++ us.map f := by
  induction us generalizing init with
  | nil => simp
  | cons u us ih =>
    simp only [List.forIn_cons, List.map_cons]
    change Id.run (forIn us (init ++ [f u]) (fun u s => do pure (ForInStep.yield (s ++ [f u])))) = _
    rw [ih]
    simp [List.append_assoc]

theorem forIn_append_lists {ι : Type} (us : List ι) (f : ι → List Clause) (init : List Clause) :
    Id.run (forIn us init (fun u s => do pure (ForInStep.yield (s ++ f u)))) =
      init ++ us.flatMap f := by
  induction us generalizing init with
  | nil => simp
  | cons u us ih =>
    simp only [List.forIn_cons, List.flatMap_cons]
    change Id.run (forIn us (init ++ f u) (fun u s => do pure (ForInStep.yield (s ++ f u)))) = _
    rw [ih]
    simp [List.append_assoc]


def gateRows (X : Functional) (j : ℕ) : List Clause :=
  let g := X.gates[j]!
  let b := X.base j
  let aux := b + g.outputs
  [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨aux+v,true⟩ : Literal))).toFinset] ++
  ((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
    (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
      fun v => (⟨aux+v,true⟩ : Literal))).toFinset)) ++
  ((List.range g.outputs).map fun o => (((⟨b+o,false⟩ : Literal) ::
    (((List.range (2 ^ g.inputs.length)).filter fun v => (g.table[v]!.getD o false)).map
      fun v => (⟨aux+v,true⟩ : Literal))).toFinset))

theorem clauses_eq (X : Functional) :
    (functionalExact X).clauses =
      X.choices.map (fun I => I.image (fun u => (⟨u,true⟩ : Literal))) ++
      ((List.range X.gates.length).flatMap (gateRows X)) ++
      X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause)) := by
  have hstep : ∀ j : ℕ, ∀ s : List Clause,
      (do
        let g := X.gates[j]!
        let b := X.base j
        let aux := b + g.outputs
        let mut rows := s
        rows := rows ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨aux+v,true⟩ : Literal))).toFinset]
        for l in List.range g.inputs.length do
          rows := rows ++ [(((⟨g.inputs[l]!,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
              fun v => (⟨aux+v,true⟩ : Literal))).toFinset)]
        for o in List.range g.outputs do
          rows := rows ++ [(((⟨b+o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => (g.table[v]!.getD o false)).map
              fun v => (⟨aux+v,true⟩ : Literal))).toFinset)]
        pure (ForInStep.yield rows) : Id (ForInStep (List Clause))) =
      (pure (ForInStep.yield (s ++ gateRows X j)) : Id (ForInStep (List Clause))) := by
    intro j s
    set g := X.gates[j]! with hg
    set b := X.base j with hb
    have h1 := forIn_append_rows (ι := ℕ) (List.range g.inputs.length)
      (fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset))
      (s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset])
    have h2 := forIn_append_rows (ι := ℕ) (List.range g.outputs)
      (fun o => (((⟨b + o,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => (g.table[v]!.getD o false)).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset))
      (s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset] ++
        ((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
          (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
            fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)))
    have c1 : (do
        let __s ← forIn (List.range g.inputs.length)
            (s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset])
            (fun l __s => do pure (ForInStep.yield (__s ++ [(((⟨g.inputs[l]!,false⟩ : Literal) ::
              (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
                fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))
        pure (ForInStep.yield __s) : Id (ForInStep (List Clause))) =
      (pure (ForInStep.yield ((s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset]) ++
        ((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
          (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
            fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)))) : Id (ForInStep (List Clause))) := by
      exact congrArg (fun y => (pure (ForInStep.yield y) : Id (ForInStep (List Clause)))) h1
    have c2 : ∀ t : List Clause,
        Id.run (forIn (List.range g.outputs) t
          (fun o s => do pure (ForInStep.yield (s ++ [(((⟨b + o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))) =
        t ++ ((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)) := by
      intro t
      exact forIn_append_rows (List.range g.outputs)
        (fun o => (((⟨b + o,false⟩ : Literal) ::
          (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
            fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)) t
    have hcomp : ∀ t : List Clause,
        Id.run (forIn (List.range g.outputs) t
          (fun o s => do pure (ForInStep.yield (s ++ [(((⟨b + o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))) =
        t ++ ((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)) := c2
    -- goal in Id.run form:
    have hgoal : Id.run (forIn (List.range g.outputs)
        (Id.run (forIn (List.range g.inputs.length)
          (s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset])
          (fun l s => do pure (ForInStep.yield (s ++ [(((⟨g.inputs[l]!,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))))
        (fun o s => do pure (ForInStep.yield (s ++ [(((⟨b + o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))) =
      (s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset] ++
        ((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
          (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
            fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)) ++
        ((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
          (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
            fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset))) := by
      rw [h1, hcomp]
    -- connect: the goal's do-block, after `set`, is defeq to hgoal's LHS wrapped in pure/yield
    have hgoal2 : (do
        let __s ← forIn (List.range g.inputs.length)
            (s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset])
            (fun l __s => do pure (ForInStep.yield (__s ++ [(((⟨g.inputs[l]!,false⟩ : Literal) ::
              (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
                fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))
        let __s ← forIn (List.range g.outputs) __s
            (fun o __s => do pure (ForInStep.yield (__s ++ [(((⟨b + o,false⟩ : Literal) ::
              (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
                fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)])))
        pure (ForInStep.yield __s) : Id (ForInStep (List Clause))) =
      (pure (ForInStep.yield ((s ++ [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset] ++
          ((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)) ++
          ((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
            (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
              fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset))))) : Id (ForInStep (List Clause))) := by
      exact congrArg (fun y => (pure (ForInStep.yield y) : Id (ForInStep (List Clause)))) hgoal
    exact hgoal2.trans (by simp only [gateRows, hg, hb, List.append_assoc])
  have hlam : (fun (j : ℕ) (__s : List Clause) => do
        let __s ← forIn (List.range X.gates[j]!.inputs.length)
            (__s ++ [(List.map (fun v => { var := X.base j + X.gates[j]!.outputs + v, pos := true })
                  (List.range (2 ^ X.gates[j]!.inputs.length))).toFinset])
            fun l __s => pure (ForInStep.yield (__s ++
              [({ var := X.gates[j]!.inputs[l]!, pos := false } ::
                    List.map (fun v => { var := X.base j + X.gates[j]!.outputs + v, pos := true })
                      (List.filter (fun v => v.testBit l) (List.range (2 ^ X.gates[j]!.inputs.length)))).toFinset]))
        let __s ← forIn (List.range X.gates[j]!.outputs) __s fun o __s => pure (ForInStep.yield (__s ++
          [({ var := X.base j + o, pos := false } ::
                List.map (fun v => { var := X.base j + X.gates[j]!.outputs + v, pos := true })
                  (List.filter (fun v => (X.gates[j]!.table[v]!).getD o false) (List.range (2 ^ X.gates[j]!.inputs.length)))).toFinset]))
        pure (ForInStep.yield __s)) =
      (fun (j : ℕ) (s : List Clause) => (pure (ForInStep.yield (s ++ gateRows X j)) : Id (ForInStep (List Clause)))) := by
    funext j s
    exact hstep j s
  unfold functionalExact
  simp only [Id.run]
  rw [hlam]
  have houter := forIn_append_lists (ι := ℕ) (List.range X.gates.length) (fun j => gateRows X j)
    (X.choices.map (fun I => I.image (fun u => (⟨u,true⟩ : Literal))))
  simp only [Id.run] at houter ⊢
  rw [houter]
  rfl



/-! ## Counting finish: `proposition_16_exact_size` -/

theorem sum_map_card_le {α : Type} (xs : List ℕ) (f : ℕ → Finset α) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).card ≤ C) :
    (xs.map (fun x => (f x).card)).sum ≤ xs.length * C := by
  have h1 : (xs.map (fun x => (f x).card)).sum ≤ (xs.map fun _ => C).sum := by
    apply List.sum_le_sum
    intro x hx
    exact h x hx
  have h2 : (xs.map fun _ => C).sum = xs.length * C := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  rwa [h2] at h1

theorem gateRows_card_le (X : Functional) (j : ℕ)
    (hsize : (X.gates[j]!).size ≤ 10) (hin : (X.gates[j]!).inputs.length ≤ 3)
    (hout : (X.gates[j]!).outputs ≤ 2) :
    ((gateRows X j).map Finset.card).sum ≤ 53 := by
  set g := X.gates[j]! with hg
  set b := X.base j with hb
  have hpow : 2 ^ g.inputs.length ≤ 8 := Nat.pow_le_pow_right (by norm_num) hin
  have hc1 : ((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v, true⟩ : Literal))).toFinset.card ≤ 8 := by
    have h := List.toFinset_card_le ((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v, true⟩ : Literal)))
    rw [List.length_map, List.length_range] at h
    omega
  have hc2 : ∀ l ∈ List.range g.inputs.length,
      (((⟨g.inputs[l]!,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset).card ≤ 9 := by
    intro l _
    have h := List.toFinset_card_le (((⟨g.inputs[l]!,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))))
    simp only [List.length_cons, List.length_map] at h
    have hflen : ((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).length ≤ 2 ^ g.inputs.length := by
      have := List.length_filter_le (fun v => Nat.testBit v l) (List.range (2 ^ g.inputs.length))
      simpa using this
    omega
  have hc3 : ∀ o ∈ List.range g.outputs,
      (((⟨b + o,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset).card ≤ 9 := by
    intro o _
    have h := List.toFinset_card_le (((⟨b + o,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))))
    simp only [List.length_cons, List.length_map] at h
    have hflen : ((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).length ≤ 2 ^ g.inputs.length := by
      have := List.length_filter_le (fun v => ((g.table[v]! : List Bool).getD o false)) (List.range (2 ^ g.inputs.length))
      simpa using this
    omega
  have hs2 : (((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)).map Finset.card).sum ≤ 27 := by
    have hle : ∀ l ∈ List.range g.inputs.length,
        (((⟨g.inputs[l]!,false⟩ : Literal) ::
          (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
            fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset).card ≤ 9 := hc2
    have step : (((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)).map Finset.card).sum ≤
        ((List.range g.inputs.length).map fun _ => (9 : ℕ)).sum := by
      rw [List.map_map]
      apply List.sum_le_sum
      intro l hl
      exact hc2 l hl
    have hconst : ((List.range g.inputs.length).map fun _ => (9 : ℕ)).sum = g.inputs.length * 9 := by
      induction g.inputs.length with
      | zero => simp
      | succ n ih => simp [List.range_succ, ih]; ring
    have h9 : g.inputs.length * 9 ≤ 27 := by
      have hh := Nat.mul_le_mul_right 9 hin
      omega
    omega
  have hs3 : (((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)).map Finset.card).sum ≤ 18 := by
    have step : (((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)).map Finset.card).sum ≤
        ((List.range g.outputs).map fun _ => (9 : ℕ)).sum := by
      rw [List.map_map]
      apply List.sum_le_sum
      intro o ho
      exact hc3 o ho
    have hconst : ((List.range g.outputs).map fun _ => (9 : ℕ)).sum = g.outputs * 9 := by
      induction g.outputs with
      | zero => simp
      | succ n ih => simp [List.range_succ, ih]; ring
    have h9 : g.outputs * 9 ≤ 18 := by
      have hh := Nat.mul_le_mul_right 9 hout
      omega
    omega
  have hrows : (gateRows X j).map Finset.card =
      [((List.range (2 ^ g.inputs.length)).map (fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset.card] ++
      (((List.range g.inputs.length).map fun l => (((⟨g.inputs[l]!,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => Nat.testBit v l).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)).map Finset.card) ++
      (((List.range g.outputs).map fun o => (((⟨b + o,false⟩ : Literal) ::
        (((List.range (2 ^ g.inputs.length)).filter fun v => ((g.table[v]! : List Bool).getD o false)).map
          fun v => (⟨b + g.outputs + v,true⟩ : Literal))).toFinset)).map Finset.card) := by
    simp [gateRows, hg, hb]
  rw [hrows]
  simp only [List.map_append, List.sum_append, List.sum_singleton]
  omega

theorem functionalExact_size_le (X : Functional) (hX : GateBound X) :
    (functionalExact X).N + literalCount (functionalExact X) ≤
      X.free + (X.choices.map Finset.card).sum +
      (X.gates.length * 63) + X.fixings.length := by
  have hN : (functionalExact X).N = X.dim := rfl
  rw [hN, literalCount, clauses_eq]
  have hdim : X.dim = X.free + (X.gates.map Gate.size).sum := rfl
  have hlit : ((X.choices.map (fun I => I.image (fun u => (⟨u,true⟩ : Literal))) ++
      ((List.range X.gates.length).flatMap (gateRows X)) ++
      (X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause)))).map Finset.card).sum ≤
      (X.choices.map Finset.card).sum + X.gates.length * 53 + X.fixings.length := by
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    have hch : ((X.choices.map (fun I : Finset ℕ => (I.image fun u => (⟨u,true⟩ : Literal)))).map Finset.card).sum ≤
        (X.choices.map Finset.card).sum := by
      rw [List.map_map]
      apply List.sum_le_sum
      intro I hI
      exact Finset.card_image_le
    have hfix : ((X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause))).map Finset.card).sum = X.fixings.length := by
      have h1 : ((X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause))).map Finset.card) =
          X.fixings.map (fun _ => 1) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro ub _
        simp
      rw [h1]
      have h2 : (X.fixings.map fun _ => (1 : ℕ)).sum = X.fixings.length := by
        induction X.fixings with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      exact h2
    have hgate : (((List.range X.gates.length).flatMap (gateRows X)).map Finset.card).sum ≤
        X.gates.length * 53 := by
      have hper : ∀ j ∈ List.range X.gates.length,
          ((gateRows X j).map Finset.card).sum ≤ 53 := by
        intro j hj
        simp only [List.mem_range] at hj
        obtain ⟨hs, hi, ho, _⟩ := hX j hj
        have h := gateRows_card_le X j hs hi ho
        omega
      have e1 : ((List.range X.gates.length).flatMap (gateRows X)).map Finset.card =
          (List.range X.gates.length).flatMap (fun j => (gateRows X j).map Finset.card) := by
        rw [List.map_flatMap]
      have eflat : ∀ (f : ℕ → List ℕ), ((List.range X.gates.length).flatMap f).sum =
          ((List.range X.gates.length).map (fun j => (f j).sum)).sum := by
        intro f
        induction (List.range X.gates.length) with
        | nil => simp
        | cons y ys ih => simp [ih, List.sum_append, List.flatMap_cons]
      rw [e1, eflat]
      have h3 : ((List.range X.gates.length).map (fun j => ((gateRows X j).map Finset.card).sum)).sum ≤
          ((List.range X.gates.length).map fun _ => (53 : ℕ)).sum := by
        apply List.sum_le_sum
        intro j hj
        exact hper j hj
      have hconst : ((List.range X.gates.length).map fun _ => (53 : ℕ)).sum = X.gates.length * 53 := by
        induction X.gates.length with
        | zero => simp
        | succ n ih => simp [List.range_succ, ih]; ring
      omega
    omega
  have hsumsize : (X.gates.map Gate.size).sum ≤ X.gates.length * 10 := by
    have step : (X.gates.map Gate.size).sum ≤ (X.gates.map fun _ => (10 : ℕ)).sum := by
      apply List.sum_le_sum
      intro g hg
      have hmem : ∃ j, j < X.gates.length ∧ X.gates[j]! = g := by
        obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
        refine ⟨j, by omega, ?_⟩
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact congrArg (fun x => x) hgj
      obtain ⟨j, hj, hgj⟩ := hmem
      obtain ⟨hs, -, -, -⟩ := hX j hj
      rw [← hgj]
      exact hs
    have hconst : (X.gates.map fun _ => (10 : ℕ)).sum = X.gates.length * 10 := by
      induction X.gates with
      | nil => simp
      | cons y ys ih => simp [ih]; ring
    omega
  rw [hdim]
  omega


theorem residueBits_le (K : ℕ) (hK : 1 ≤ K) : residueBits K ≤ Nat.log 2 K + 2 := by
  unfold residueBits
  have h1 : 2*K - 1 < 2 ^ (Nat.log 2 K + 2) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) K
    have e : (2:ℕ) ^ (Nat.log 2 K + 2) = 2 * 2 ^ (Nat.log 2 K + 1) := by rw [pow_succ]; ring
    omega
  have h2 := Nat.log_lt_of_lt_pow (b := 2) (x := Nat.log 2 K + 2) (by omega : 2*K-1 ≠ 0) h1
  omega

theorem prod_ge_two (a : Params) (ha : a.Valid) : 2 ≤ a.prod := by
  have hh : 1 ≤ a.h := ha.2.2.1
  have hle : 2 ^ a.h ≤ a.prod := ha.2.2.2.2.2.2.1
  have h2h : (2:ℕ) ≤ 2 ^ a.h := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) hh
  exact le_trans h2h hle

theorem psum_ge_two (a : Params) (ha : a.Valid) : 2 ≤ a.p.sum := by
  have h2 := prod_ge_two a ha
  have hq : ∀ q ∈ a.p, 2 ≤ q := ha.2.2.2.2.1
  unfold Params.prod at h2
  cases hp : a.p with
  | nil => simp [hp] at h2
  | cons q qs =>
    simp only [List.sum_cons]
    have hq1 : 2 ≤ q := hq q (by rw [hp]; simp)
    omega

theorem gates_le_gateBound (a : Params) (ha : a.Valid) :
    (residueSystem a).model.gates.length ≤ gateBound a := by
  obtain ⟨hg, -, -, -, -⟩ := residueSystem_spec a ha
  have hprod : 1 ≤ a.prod := by have := prod_ge_two a ha; omega
  have hD : (1:ℕ) ≤ a.D := by have := ha.2.2.2.1; omega
  have hb1 : residueBits a.prod ≤ Nat.log 2 a.prod + 2 := residueBits_le a.prod hprod
  have hb2 : residueBits a.D ≤ Nat.log 2 a.D + 2 := residueBits_le a.D hD
  have hS : 2 ≤ a.p.sum := psum_ge_two a ha
  have hm : 1 ≤ a.m := ha.1
  have hr : 1 ≤ a.r := ha.2.1
  have hh : 1 ≤ a.h := ha.2.2.1
  have hMH1 : (1:ℕ) ≤ a.m * a.h := Nat.mul_le_mul hm hh
  rw [hg]
  unfold gateBound
  have key1 : a.m * (2 + a.p.sum * (3 * residueBits a.prod + 1)) ≤
      6 * a.m * a.p.sum * (Nat.log 2 a.prod + 2) := by
    have hB' : 3 * residueBits a.prod + 1 ≤ 3 * (Nat.log 2 a.prod + 2) + 1 := by omega
    have h1 : a.p.sum * (3 * residueBits a.prod + 1) ≤ a.p.sum * (3 * (Nat.log 2 a.prod + 2) + 1) :=
      Nat.mul_le_mul_left _ hB'
    have e1 : a.p.sum * (3 * (Nat.log 2 a.prod + 2) + 1) =
        a.p.sum * (3 * (Nat.log 2 a.prod + 2)) + a.p.sum := by ring
    have hS2 : 2 + a.p.sum ≤ a.p.sum * (3 * (Nat.log 2 a.prod + 2)) := by
      calc 2 + a.p.sum ≤ a.p.sum + a.p.sum := add_le_add_left hS _
        _ = a.p.sum * 2 := by ring
        _ ≤ a.p.sum * (3 * (Nat.log 2 a.prod + 2)) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 + a.p.sum * (3 * residueBits a.prod + 1) ≤
        2 * (a.p.sum * (3 * (Nat.log 2 a.prod + 2))) := by
      calc 2 + a.p.sum * (3 * residueBits a.prod + 1)
          ≤ 2 + (a.p.sum * (3 * (Nat.log 2 a.prod + 2)) + a.p.sum) :=
            add_le_add_right (le_trans h1 (le_of_eq e1)) 2
        _ = (2 + a.p.sum) + a.p.sum * (3 * (Nat.log 2 a.prod + 2)) := by ring
        _ ≤ a.p.sum * (3 * (Nat.log 2 a.prod + 2)) + a.p.sum * (3 * (Nat.log 2 a.prod + 2)) :=
            add_le_add_left hS2 _
        _ = 2 * (a.p.sum * (3 * (Nat.log 2 a.prod + 2))) := by ring
    calc a.m * (2 + a.p.sum * (3 * residueBits a.prod + 1))
        ≤ a.m * (2 * (a.p.sum * (3 * (Nat.log 2 a.prod + 2)))) := Nat.mul_le_mul_left _ h3
      _ = 6 * a.m * a.p.sum * (Nat.log 2 a.prod + 2) := by ring
  have key2 : a.r * (2 + (a.m * a.h) * (3 * residueBits a.D + 1)) ≤
      6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2) := by
    have hB' : 3 * residueBits a.D + 1 ≤ 3 * (Nat.log 2 a.D + 2) + 1 := by omega
    have h1 : (a.m * a.h) * (3 * residueBits a.D + 1) ≤ (a.m * a.h) * (3 * (Nat.log 2 a.D + 2) + 1) :=
      Nat.mul_le_mul_left _ hB'
    have e1 : (a.m * a.h) * (3 * (Nat.log 2 a.D + 2) + 1) =
        (a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) + (a.m * a.h) := by ring
    have hS2 : 2 + (a.m * a.h) ≤ (a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) := by
      have h2le : (2:ℕ) ≤ 5 * (a.m * a.h) := by
        calc (2:ℕ) ≤ 5 := by norm_num
          _ = 5 * 1 := by ring
          _ ≤ 5 * (a.m * a.h) := Nat.mul_le_mul_left _ hMH1
      calc 2 + (a.m * a.h) ≤ 5 * (a.m * a.h) + (a.m * a.h) := by omega
        _ = 6 * (a.m * a.h) := by ring
        _ ≤ (a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) := by
            have h6 : (6:ℕ) ≤ 3 * (Nat.log 2 a.D + 2) := by omega
            have h := Nat.mul_le_mul_right (a.m * a.h) h6
            exact le_trans h (le_of_eq (by ring))
    have h3 : 2 + (a.m * a.h) * (3 * residueBits a.D + 1) ≤
        2 * ((a.m * a.h) * (3 * (Nat.log 2 a.D + 2))) := by
      calc 2 + (a.m * a.h) * (3 * residueBits a.D + 1)
          ≤ 2 + ((a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) + (a.m * a.h)) :=
            add_le_add_right (le_trans h1 (le_of_eq e1)) 2
        _ = (2 + (a.m * a.h)) + (a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) := by ring
        _ ≤ (a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) + (a.m * a.h) * (3 * (Nat.log 2 a.D + 2)) :=
            add_le_add_left hS2 _
        _ = 2 * ((a.m * a.h) * (3 * (Nat.log 2 a.D + 2))) := by ring
    calc a.r * (2 + (a.m * a.h) * (3 * residueBits a.D + 1))
        ≤ a.r * (2 * ((a.m * a.h) * (3 * (Nat.log 2 a.D + 2)))) := Nat.mul_le_mul_left _ h3
      _ = 6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2) := by ring
  omega

theorem fixings_le_gateBound (a : Params) (ha : a.Valid) :
    (residueSystem a).model.fixings.length ≤ 3 * gateBound a := by
  obtain ⟨-, hf, -, -, -⟩ := residueSystem_spec a ha
  have hprod : 1 ≤ a.prod := by have := prod_ge_two a ha; omega
  have hD : (1:ℕ) ≤ a.D := by have := ha.2.2.2.1; omega
  have hb1 : residueBits a.prod ≤ Nat.log 2 a.prod + 2 := residueBits_le a.prod hprod
  have hb2 : residueBits a.D ≤ Nat.log 2 a.D + 2 := residueBits_le a.D hD
  have hS : 2 ≤ a.p.sum := psum_ge_two a ha
  have hm : 1 ≤ a.m := ha.1
  have hr : 1 ≤ a.r := ha.2.1
  have hh : 1 ≤ a.h := ha.2.2.1
  have hMH1 : (1:ℕ) ≤ a.m * a.h := Nat.mul_le_mul hm hh
  refine le_trans hf ?_
  unfold gateBound
  have key1 : a.m * (3 * a.p.sum + residueBits a.prod) ≤
      3 * (6 * a.m * a.p.sum * (Nat.log 2 a.prod + 2)) := by
    have h1 : 3 * a.p.sum + residueBits a.prod ≤ 3 * a.p.sum + (Nat.log 2 a.prod + 2) :=
      add_le_add_right hb1 _
    have h2 : 3 * a.p.sum ≤ 3 * (a.p.sum * (Nat.log 2 a.prod + 2)) := by
      have h3S : a.p.sum ≤ a.p.sum * (Nat.log 2 a.prod + 2) := by
        calc a.p.sum = a.p.sum * 1 := by ring
        _ ≤ a.p.sum * (Nat.log 2 a.prod + 2) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_left 3 h3S
    have h3 : Nat.log 2 a.prod + 2 ≤ a.p.sum * (Nat.log 2 a.prod + 2) := by
      calc Nat.log 2 a.prod + 2 = 1 * (Nat.log 2 a.prod + 2) := by ring
      _ ≤ a.p.sum * (Nat.log 2 a.prod + 2) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 3 * a.p.sum + (Nat.log 2 a.prod + 2) ≤ 18 * a.p.sum * (Nat.log 2 a.prod + 2) := by
      calc 3 * a.p.sum + (Nat.log 2 a.prod + 2)
          ≤ 3 * (a.p.sum * (Nat.log 2 a.prod + 2)) + a.p.sum * (Nat.log 2 a.prod + 2) :=
            add_le_add h2 h3
        _ = 4 * (a.p.sum * (Nat.log 2 a.prod + 2)) := by ring
        _ ≤ 18 * (a.p.sum * (Nat.log 2 a.prod + 2)) := by
            have hX : (0:ℕ) ≤ a.p.sum * (Nat.log 2 a.prod + 2) := Nat.zero_le _
            omega
        _ = 18 * a.p.sum * (Nat.log 2 a.prod + 2) := by ring
    calc a.m * (3 * a.p.sum + residueBits a.prod)
        ≤ a.m * (3 * a.p.sum + (Nat.log 2 a.prod + 2)) := Nat.mul_le_mul_left _ h1
      _ ≤ a.m * (18 * a.p.sum * (Nat.log 2 a.prod + 2)) := Nat.mul_le_mul_left _ h4
      _ = 3 * (6 * a.m * a.p.sum * (Nat.log 2 a.prod + 2)) := by ring
  have key2 : a.r * (3 * (a.m * a.h) + residueBits a.D) ≤
      3 * (6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2)) := by
    have h1 : 3 * (a.m * a.h) + residueBits a.D ≤ 3 * (a.m * a.h) + (Nat.log 2 a.D + 2) :=
      add_le_add_right hb2 _
    have h2 : 3 * (a.m * a.h) ≤ 3 * ((a.m * a.h) * (Nat.log 2 a.D + 2)) := by
      have h3S : (a.m * a.h) ≤ (a.m * a.h) * (Nat.log 2 a.D + 2) := by
        calc (a.m * a.h) = (a.m * a.h) * 1 := by ring
        _ ≤ (a.m * a.h) * (Nat.log 2 a.D + 2) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_left 3 h3S
    have h3 : Nat.log 2 a.D + 2 ≤ (a.m * a.h) * (Nat.log 2 a.D + 2) := by
      calc Nat.log 2 a.D + 2 = 1 * (Nat.log 2 a.D + 2) := by ring
      _ ≤ (a.m * a.h) * (Nat.log 2 a.D + 2) := Nat.mul_le_mul_right _ hMH1
    have h4 : 3 * (a.m * a.h) + (Nat.log 2 a.D + 2) ≤ 18 * (a.m * a.h) * (Nat.log 2 a.D + 2) := by
      calc 3 * (a.m * a.h) + (Nat.log 2 a.D + 2)
          ≤ 3 * ((a.m * a.h) * (Nat.log 2 a.D + 2)) + (a.m * a.h) * (Nat.log 2 a.D + 2) :=
            add_le_add h2 h3
        _ = 4 * ((a.m * a.h) * (Nat.log 2 a.D + 2)) := by ring
        _ ≤ 18 * ((a.m * a.h) * (Nat.log 2 a.D + 2)) := by
            have hX : (0:ℕ) ≤ (a.m * a.h) * (Nat.log 2 a.D + 2) := Nat.zero_le _
            omega
        _ = 18 * (a.m * a.h) * (Nat.log 2 a.D + 2) := by ring
    calc a.r * (3 * (a.m * a.h) + residueBits a.D)
        ≤ a.r * (3 * (a.m * a.h) + (Nat.log 2 a.D + 2)) := Nat.mul_le_mul_left _ h1
      _ ≤ a.r * (18 * (a.m * a.h) * (Nat.log 2 a.D + 2)) := Nat.mul_le_mul_left _ h4
      _ = 3 * (6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2)) := by ring
  omega

theorem choices_card_sum_le (a : Params) (ha : a.Valid) :
    (((residueSystem a).model.choices).map Finset.card).sum ≤ a.m * a.p.sum := by
  obtain ⟨-, -, -, hch, -⟩ := residueSystem_spec a ha
  rw [hch]
  have hper : ∀ (i j : ℕ), j ∈ List.range a.p.length →
      (((List.range a.p[j]!).map (a.freeID i j)).toFinset).card ≤ a.p[j]! := by
    intro i j _
    have h := List.toFinset_card_le ((List.range a.p[j]!).map (a.freeID i j))
    simp only [List.length_map, List.length_range] at h
    exact h
  have hrow : ∀ i : ℕ,
      (((List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)).map Finset.card).sum ≤ a.p.sum := by
    intro i
    have step : (((List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)).map Finset.card).sum ≤
        ((List.range a.p.length).map (fun j => a.p[j]!)).sum := by
      rw [List.map_map]
      apply List.sum_le_sum
      intro j hj
      exact hper i j hj
    have heq : ((List.range a.p.length).map (fun j => a.p[j]!)).sum = a.p.sum :=
      map_range_getElem_sum a.p
    omega
  rw [List.map_flatMap]
  have aux : ∀ xs : List ℕ,
      ((xs.flatMap (fun i => ((List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)).map Finset.card))).sum ≤ xs.length * a.p.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.sum_append, List.length_cons]
      have hy := hrow y
      have hsucc : (ys.length + 1) * a.p.sum = ys.length * a.p.sum + a.p.sum := by ring
      omega
  have h := aux (List.range a.m)
  rw [List.length_range] at h
  exact h

theorem proposition_16_exact_size (a : Params) (ha : a.Valid) :
    (functionalExact (residueSystem a).model).N +
      literalCount (functionalExact (residueSystem a).model) ≤
    2*a.m*a.p.sum + 66*gateBound a := by
  obtain ⟨-, -, hfree, -, hgb⟩ := residueSystem_spec a ha
  have h := functionalExact_size_le (residueSystem a).model hgb
  have hg := gates_le_gateBound a ha
  have hf := fixings_le_gateBound a ha
  have hc := choices_card_sum_le a ha
  rw [hfree] at h
  have hg63 : (residueSystem a).model.gates.length * 63 ≤ gateBound a * 63 :=
    Nat.mul_le_mul_right 63 hg
  have htotal : (functionalExact (residueSystem a).model).N +
        literalCount (functionalExact (residueSystem a).model) ≤
      (a.m * a.p.sum + (((residueSystem a).model.choices).map Finset.card).sum) +
        (gateBound a * 63 + 3 * gateBound a) := by
    have h1 : ((residueSystem a).model.gates.length * 63 + (residueSystem a).model.fixings.length) ≤
        gateBound a * 63 + 3 * gateBound a := add_le_add hg63 hf
    omega
  have h66 : gateBound a * 63 + 3 * gateBound a = 66 * gateBound a := by ring
  have h2mp : (2:ℕ) * a.m * a.p.sum = a.m * a.p.sum + a.m * a.p.sum := by ring
  omega

end ChvatalOneHard398.SAT

theorem solution (a : ChvatalOneHard398.SAT.Params) (ha : a.Valid) :
    (ChvatalOneHard398.SAT.functionalExact (ChvatalOneHard398.SAT.residueSystem a).model).N +
      ChvatalOneHard398.SAT.literalCount (ChvatalOneHard398.SAT.functionalExact (ChvatalOneHard398.SAT.residueSystem a).model) ≤
    2*a.m*a.p.sum + 66*ChvatalOneHard398.SAT.gateBound a :=
  ChvatalOneHard398.SAT.proposition_16_exact_size a ha
