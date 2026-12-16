-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_child_metadata_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:56:45.996597+00:00
-- url     : https://prove2.me/submissions/b80f33e9-dad7-4581-8307-6e89a869aa08

import Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private allocationCells smallDivisor from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

namespace AdaptiveRefresh.Main.Reduction

theorem allocationCells_le_reported (edits : List PieceEdit) :
    (edits.map allocationCells).sum ≤ 4*(edits.map pieceEditRecords).sum := by
  induction edits with
  | nil => simp
  | cons edit rest ih =>
    cases edit <;> simp [allocationCells,childInputCells,pieceEditRecords] <;> omega

theorem scheduler_input_space {m d stride firstRows laterRows : ℕ} (hm : 2 ≤ m)
    (power : m^(d+1) ≤ stride) (reported : firstRows+laterRows+1 ≤ m^d) :
    18*stride + childInputCells m m + 4*(firstRows+laterRows) ≤ 32*stride := by
  have one : 1 ≤ m^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have small : m^d ≤ stride := (Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans (by rwa [← pow_succ])
  have big : m ≤ stride := (Nat.le_mul_of_pos_left _ (by omega : 0 < m^d)).trans (by rwa [← pow_succ])
  unfold childInputCells; omega

set_option maxHeartbeats 650000 in
theorem allocateChildInputCode_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep allocateChildInputCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) (s.nr 14)) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rr 14) ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.nr j = s.nr j) := by
  simp [allocateChildInputCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,childInputCells,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  repeat' apply And.intro
  all_goals try omega
  all_goals try rw [show 1 + (1 + s.nr 58) = 2 + s.nr 58 by omega]
  intro j lower ne
  simp (disch := omega) [Function.update_apply,ne]

private theorem metadataAddress_run (tail : List ArithmeticInstruction) (s : ArithmeticState)
    (hp : s.pc = 0) (hl : s.halted = false) :
    (arithmeticStep (metadataAddressCode ++ tail))^[6] s =
      {s with pc := 6,nr := Function.update (Function.update s.nr 8 1) 9 (metadataHead s)} := by
  simp [metadataAddressCode,metadataHead,Function.iterate_succ_apply',arithmeticStep,hp,hl]
  first | omega | (funext j; simp [Function.update_apply]; split_ifs <;> omega)

private def metadataMemory (nr nm : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [] => nm
  | base, reg :: regs => metadataMemory nr (Function.update nm base (nr reg)) (base+1) regs

private def metadataRegs (nr nm : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [] => nr
  | base, reg :: regs => metadataRegs (Function.update nr reg (nm base)) nm (base+1) regs

private theorem memory_cursor (nr nm : ℕ → ℕ) (base v : ℕ) (regs : List ℕ) (safe : 9 ∉ regs) :
    metadataMemory (Function.update nr 9 v) nm base regs = metadataMemory nr nm base regs := by
  induction regs generalizing base nm with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mem_cons,not_or] at safe
    simp [metadataMemory,Function.update_of_ne (Ne.symm safe.1),ih _ _ safe.2]

private theorem regs_cursor (nr nm : ℕ → ℕ) (base v : ℕ) (regs : List ℕ) (safe : 9 ∉ regs) :
    metadataRegs (Function.update nr 9 v) nm base regs = Function.update (metadataRegs nr nm base regs) 9 v := by
  induction regs generalizing base nr with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mem_cons,not_or] at safe
    simp only [metadataRegs]
    rw [Function.update_comm safe.1,ih _ _ safe.2]

private theorem transfer_run (pre post : List ArithmeticInstruction) (store : Bool)
    (regs : List ℕ) (s : ArithmeticState) (hp : s.pc = pre.length) (hl : s.halted = false)
    (one : s.nr 8 = 1) (safe : ∀ r ∈ regs, r ≠ 8 ∧ r ≠ 9) :
    let t := (arithmeticStep (pre ++ metadataTransfers store regs ++ post))^[2*regs.length] s
    t = {s with
      pc := pre.length+2*regs.length
      nr := Function.update (if store then s.nr else metadataRegs s.nr s.nm (s.nr 9) regs) 9 (s.nr 9+regs.length)
      nm := if store then metadataMemory s.nr s.nm (s.nr 9) regs else s.nm} := by
  induction regs generalizing pre s with
  | nil => simp [metadataRegs,metadataMemory,← hp]
  | cons r rs ih =>
    let op : ArithmeticInstruction := if store then .natStore 9 r else .natLoad r 9
    let next := pre ++ [op,.natAdd 9 9 8]
    let p := pre ++ metadataTransfers store (r::rs) ++ post
    have fetch : p[pre.length]? = some op ∧ p[pre.length+1]? = some (.natAdd 9 9 8) := by
      simp [p,op,metadataTransfers,List.append_assoc,List.getElem?_append_right]
    have shape : next ++ metadataTransfers store rs ++ post = p := by
      simp [p,next,op,metadataTransfers,List.append_assoc]
    let u : ArithmeticState := {s with
      pc := pre.length+2
      nr := Function.update (if store then s.nr else Function.update s.nr r (s.nm (s.nr 9))) 9 (s.nr 9+1)
      nm := if store then Function.update s.nm (s.nr 9) (s.nr r) else s.nm}
    have ⟨r8,r9⟩ := safe r (by simp)
    have step : (arithmeticStep p)^[2] s = u := by
      cases store <;> simp [u,Function.iterate_succ_apply',arithmeticStep,hp,hl,fetch.1,fetch.2,op,one,
        Function.update_apply,Ne.symm r9,Ne.symm r8]
    have tail := ih next u (by simp [next,u]) hl
      (by cases store <;> simp [u,one,Ne.symm r8]) (fun j hj => safe j (List.mem_cons_of_mem r hj))
    dsimp only at tail ⊢
    rw [shape] at tail
    rw [show 2*(r::rs).length = 2*rs.length+2 by simp; omega,Function.iterate_add_apply,step,tail]
    have noCursor : 9 ∉ rs := fun h => (safe 9 (List.mem_cons_of_mem r h)).2 rfl
    cases store <;> simp [u,next,metadataMemory,metadataRegs,regs_cursor _ _ _ _ _ noCursor,
      memory_cursor _ _ _ _ _ noCursor,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


theorem metadataCode_correct (store : Bool) (s : ArithmeticState) (hp : s.pc = 0)
    (hl : s.halted = false) :
    let t := (arithmeticStep (metadataCode store))^[24] s
    t.pc = 24 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ j : Fin 9, let r := childMetadataRegisters[j.val]'(by exact j.isLt)
        if store then t.nm (metadataHead s+j.val) = s.nr r else t.nr r = s.nm (metadataHead s+j.val)) ∧
      (∀ i, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → (store = false → r ∉ childMetadataRegisters) → t.nr r = s.nr r) ∧
      (store = false → t.nm = s.nm) := by
  let u : ArithmeticState := {s with
    pc := 6
    nr := Function.update (Function.update s.nr 8 1) 9 (metadataHead s)}
  have init := metadataAddress_run (metadataTransfers store childMetadataRegisters) s hp hl
  change (arithmeticStep (metadataCode store))^[6] s = u at init
  have run := transfer_run metadataAddressCode [] store childMetadataRegisters u rfl hl
    (by simp [u]) (by intro r hr; simp [childMetadataRegisters] at hr; omega)
  simp only [List.append_nil] at run
  dsimp only at run ⊢
  rw [show 24 = 18+6 by decide,Function.iterate_add_apply,init]
  change (arithmeticStep (metadataCode store))^[18] u = _ at run
  rw [run]
  refine ⟨rfl,hl,rfl,rfl,?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> cases store <;>
      simp [childMetadataRegisters,metadataMemory,metadataRegs,u,Function.update_apply,Nat.add_assoc]
  · intro i outside
    cases store <;> simp [childMetadataRegisters,metadataMemory,u,Function.update_apply,Nat.add_assoc] <;>
      split_ifs <;> omega
  · intro r r8 r9 untouched
    cases store <;> simp [childMetadataRegisters] at untouched <;>
      simp [childMetadataRegisters,metadataRegs,u,Function.update_apply,r8,r9,untouched]
  · rintro rfl
    rfl


theorem schedulerQuotientCode_length (three : Bool) :
    (schedulerQuotientCode three).length = 14 := by cases three <;> rfl

/-- If the current prefix is the quotient at the preceding scale, the
comparison in the RAM determines its next low bit. -/
theorem quotientPrefixStep (d x k : ℕ) (hd : 0 < d) :
    let prefix' := x/(d*2^(k+1))
    let trial := 2*prefix'+1
    (if d*trial*2^k ≤ x then trial else 2*prefix') = x/(d*2^k) := by
  let base := d*2^k
  have pos : 0 < base := by dsimp [base]; positivity
  have scale : d*2^(k+1) = base*2 := by simp [base,pow_succ,Nat.mul_assoc]
  rw [scale,← Nat.div_div_eq_div_mul]
  let q := x/base
  have qr := Nat.mod_add_div q 2
  have rem := Nat.mod_lt q (by decide : 0 < 2)
  have cmp : d*(2*(q/2)+1)*2^k ≤ x ↔ 2*(q/2)+1 ≤ q := by
    change _ ↔ 2*(q/2)+1 ≤ x/base
    rw [Nat.le_div_iff_mul_le pos]
    have eq : d*(2*(q/2)+1)*2^k = (2*(q/2)+1)*base := by dsimp [base]; ring
    rw [eq]
  change (if d*(2*(q/2)+1)*2^k ≤ x then 2*(q/2)+1 else 2*(q/2)) = q
  by_cases accept : d*(2*(q/2)+1)*2^k ≤ x
  · rw [if_pos accept]
    have h := cmp.mp accept
    omega
  · rw [if_neg accept]
    have h : ¬ 2*(q/2)+1 ≤ q := fun h => accept (cmp.mpr h)
    omega

private theorem schedulerQuotientScale (three : Bool) (s : ArithmeticState) (k : ℕ)
    (hp : s.pc = 7) (hl : s.halted = false) (left : s.nr 12 = k)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) :
    let t := (arithmeticStep (schedulerQuotientCode three))^[4*k+1] s
    t = {s with
      pc := 11
      nr := Function.update (Function.update s.nr 11 (s.nr 11*2^k)) 12 0} := by
  let f := arithmeticStep (schedulerQuotientCode three)
  induction k generalizing s with
  | zero =>
    change f^[1] s = _
    have h12 : Function.update s.nr 12 0 = s.nr := by
      funext j
      by_cases h : j = 12 <;> simp [Function.update_apply,h,left]
    simp [f,schedulerQuotientCode,arithmeticStep,hp,hl,left,zero,h12]
  | succ k ih =>
    let u : ArithmeticState := {s with
      pc := 7
      nr := Function.update (Function.update s.nr 11 (s.nr 11+s.nr 11)) 12 k}
    have steps : f^[4] s = u := by
      simp [f,u,schedulerQuotientCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,left,zero,one]
    have later := ih u rfl hl (by simp [u]) (by simpa [u] using zero) (by simpa [u] using one)
    change f^[4*(k+1)+1] s = _
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega,Function.iterate_add_apply,steps]
    change f^[4*k+1] u = _ at later
    rw [later]
    simp [u,pow_succ]
    funext i
    by_cases a : i = 11 <;> by_cases b : i = 12 <;> simp [a,b] <;> ring

theorem schedulerQuotient_correct (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (initial : s.nr 33 = s.nr 31/(smallDivisor three * 2^bits)) :
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) := by
  let f := arithmeticStep (schedulerQuotientCode three)
  induction bits generalizing s with
  | zero =>
    refine ⟨1,by omega,?_⟩
    simp [f,schedulerQuotientCode,Function.iterate_one,arithmeticStep,hp,hl,left,hz] at initial ⊢
    exact initial
  | succ k ih =>
    let d := smallDivisor three
    let low := 2*s.nr 33
    let trial := low+1
    let u : ArithmeticState := {s with
      pc := 7
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        s.nr 32 k) 33 low) 10 trial) 11 (d*trial)) 12 k}
    have beforeScale : f^[7] s = u := by
      cases three
      all_goals
        simp [f,u,d,low,trial,smallDivisor,schedulerQuotientCode,arithmeticStep,
          Function.iterate_succ_apply',hp,hl,left,hz,ho]
        funext j
        by_cases a : j = 11 <;> simp [Function.update_apply,a,Nat.two_mul] <;> omega
    let v : ArithmeticState := {u with
      pc := 11
      nr := Function.update (Function.update u.nr 11 (d*trial*2^k)) 12 0}
    have scaled : f^[4*k+1] u = v := by
      have reach := schedulerQuotientScale three u k rfl hl (by simp [u])
        (by simpa [u] using hz) (by simpa [u] using ho)
      change f^[4*k+1] u = _ at reach
      rw [reach]
      simp [v,u]
    let accept := d*trial*2^k ≤ s.nr 31
    let nextCost := if accept then 3 else 2
    let w : ArithmeticState := {v with
      pc := 0
      nr := if accept then Function.update v.nr 33 trial else v.nr}
    have choose : f^[nextCost] v = w := by
      by_cases h : accept <;>
        simp [f,accept,nextCost,w,v,u,schedulerQuotientCode,arithmeticStep,Function.iterate_succ_apply',hl,h,hz]
    have unchanged (j : ℕ) (a : j ≠ 10) (b : j ≠ 11) (c : j ≠ 12) (e : j ≠ 32) (g : j ≠ 33) :
        w.nr j = s.nr j := by
      by_cases mark : accept <;> simp [mark,w,v,u,a,b,c,e,g]
    have budget : w.nr 32 = k := by by_cases mark : accept <;> simp [mark,w,v,u]
    have num := unchanged 31 (by decide) (by decide) (by decide) (by decide) (by decide)
    have next : w.nr 33 = w.nr 31/(d*2^k) := by
      rw [num]
      have step := quotientPrefixStep d (s.nr 31) k (by cases three <;> decide)
      change s.nr 33 = s.nr 31/(d*2^(k+1)) at initial
      rw [← initial] at step
      by_cases mark : accept <;> simpa [w,v,u,mark,accept,trial,low] using step
    obtain ⟨ticks,cost,res⟩ := ih w rfl hl budget
      ((unchanged 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz)
      ((unchanged 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ho) next
    have within : nextCost ≤ 3 := by dsimp [nextCost]; split <;> decide
    refine ⟨ticks+(nextCost+(4*k+1+7)),?_,?_⟩
    · have lower : k*(11+4*k) ≤ k*(11+4*(k+1)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_mul k (11+4*(k+1))]
      omega
    · rw [Function.iterate_add_apply f ticks (nextCost+(4*k+1+7)),
        Function.iterate_add_apply f nextCost (4*k+1+7),
        Function.iterate_add_apply f (4*k+1) 7,beforeScale,scaled,choose]
      obtain ⟨pc,live,quot,nat,real,regs,safe⟩ := res
      exact ⟨pc,live,quot.trans (congrArg (· / d) num),nat,real,regs,
        fun j a b c e g => (safe j a b c e g).trans (unchanged j a b c e g)⟩

theorem schedulerQuotient_from_zero (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (zero : s.nr 33 = 0) (size : s.nr 31 < smallDivisor three * 2^bits) :
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) :=
  schedulerQuotient_correct three s bits hp hl left hz ho (zero.trans (Nat.div_eq_of_lt size).symm)

theorem schedulerQuotient_word_bound (three : Bool) {bits height word : ℕ}
    (fits : height ≤ 2^bits) (kept : word ≤ 6*height) :
    word < smallDivisor three * 2^(bits+4) := by
  have positive : 0 < 2^bits := by positivity
  cases three <;> simp [smallDivisor,pow_add,Nat.mul_assoc] <;> omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (edits : List PieceEdit),
    (edits.map allocationCells).sum ≤ 4*(edits.map pieceEditRecords).sum) ∧
  (∀ {m d stride firstRows laterRows : ℕ} (hm : 2 ≤ m)
    (power : m^(d+1) ≤ stride) (reported : firstRows+laterRows+1 ≤ m^d),
    18*stride + childInputCells m m + 4*(firstRows+laterRows) ≤ 32*stride) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep allocateChildInputCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) (s.nr 14)) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rr 14) ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.nr j = s.nr j)) ∧
  (∀ (store : Bool) (s : ArithmeticState) (hp : s.pc = 0)
    (hl : s.halted = false),
    let t := (arithmeticStep (metadataCode store))^[24] s
    t.pc = 24 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ j : Fin 9, let r := childMetadataRegisters[j.val]'(by exact j.isLt)
        if store then t.nm (metadataHead s+j.val) = s.nr r else t.nr r = s.nm (metadataHead s+j.val)) ∧
      (∀ i, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → (store = false → r ∉ childMetadataRegisters) → t.nr r = s.nr r) ∧
      (store = false → t.nm = s.nm)) ∧
  (∀ (three : Bool),
    (schedulerQuotientCode three).length = 14) ∧
  (∀ (d x k : ℕ) (hd : 0 < d),
    let prefix' := x/(d*2^(k+1))
    let trial := 2*prefix'+1
    (if d*trial*2^k ≤ x then trial else 2*prefix') = x/(d*2^k)) ∧
  (∀ (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (initial : s.nr 33 = s.nr 31/(smallDivisor three * 2^bits)),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) ∧
  (∀ (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (zero : s.nr 33 = 0) (size : s.nr 31 < smallDivisor three * 2^bits),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) ∧
  (∀ (three : Bool) {bits height word : ℕ}
    (fits : height ≤ 2^bits) (kept : word ≤ 6*height),
    word < smallDivisor three * 2^(bits+4)) :=
  ⟨@allocationCells_le_reported,
    @scheduler_input_space,
    @allocateChildInputCode_correct,
    @metadataCode_correct,
    @schedulerQuotientCode_length,
    @quotientPrefixStep,
    @schedulerQuotient_correct,
    @schedulerQuotient_from_zero,
    @schedulerQuotient_word_bound⟩

#print axioms solution
