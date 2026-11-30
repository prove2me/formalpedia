-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.exists_aux_eraser
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:15.851492+00:00
-- url     : https://prove2.me/submissions/6e8ab81e-99a6-4841-a0dd-6e89246893b9

import Definitions.hex_d1.hex_1a.Def_EnumeratingComplexity224_Dichotomy_Machines

open EnumeratingComplexity224.Dichotomy

namespace EC224D1

/-- Effect of a completed instruction (the `some` branch of `machineStep`). -/
def applyInstr (p y : Word) (w : Tape) (s : Configuration) (instruction : ℕ) : Configuration :=
  let tag := instruction.unpair.1
  let data := instruction.unpair.2
  match tag with
  | 0 => { s with control := data, fuel := 0 }
  | 1 => { s with control := data.unpair.2, fuel := 0,
                  printed := insert data.unpair.1 s.printed }
  | 2 => { s with control := Nat.pair data (if w s.head then 1 else 0),
                  fuel := 0, head := s.head + 1 }
  | 3 => { s with control := Nat.pair data.unpair.2 (paddedRead p data.unpair.1),
                  fuel := 0 }
  | 4 => { s with control := Nat.pair data.unpair.2 (paddedRead y data.unpair.1),
                  fuel := 0 }
  | _ => { s with fuel := 0 }

theorem applyInstr_fuel (p y : Word) (w : Tape) (s : Configuration) (f i : ℕ) :
    applyInstr p y w { s with fuel := f } i = applyInstr p y w s i := by
  rfl

theorem applyInstr_fuel_zero (p y : Word) (w : Tape) (s : Configuration) (i : ℕ) :
    (applyInstr p y w s i).fuel = 0 := by
  unfold applyInstr
  dsimp only
  generalize (Nat.unpair i).1 = tg
  rcases tg with _ | _ | _ | _ | _ | tg <;> rfl

theorem conf_eta (c : Configuration) (h : c.fuel = 0) : c = { c with fuel := 0 } := by
  cases c; simp at h; subst h; rfl

theorem step_none (m : Machine) (p y : Word) (w : Tape) (s : Configuration)
    (h : m.evaln (s.fuel + 1) s.control = none) :
    machineStep m p y w s = { s with fuel := s.fuel + 1 } := by
  unfold machineStep; rw [h]

theorem step_some (m : Machine) (p y : Word) (w : Tape) (s : Configuration) (i : ℕ)
    (h : m.evaln (s.fuel + 1) s.control = some i) :
    machineStep m p y w s = applyInstr p y w s i := by
  unfold machineStep; rw [h]; rfl

/-- One macro step for a partial instruction function `f`. -/
def MStep (f : ℕ →. ℕ) (p y : Word) (w : Tape) (s s' : Configuration) : Prop :=
  ∃ i ∈ f s.control, s' = applyInstr p y w s i

def MReach (f : ℕ →. ℕ) (p y : Word) (w : Tape) : Configuration → Configuration → Prop :=
  Relation.ReflTransGen (MStep f p y w)

/-- Every stage configuration is a fuel-variant of a macro-reachable configuration. -/
theorem run_reach (m : Machine) (p y : Word) (w : Tape) :
    ∀ t, ∃ s, MReach m.eval p y w default s ∧
      machineRun m p y w t = { s with fuel := (machineRun m p y w t).fuel } := by
  intro t
  induction t with
  | zero => exact ⟨default, Relation.ReflTransGen.refl, rfl⟩
  | succ t ih =>
    obtain ⟨s, hs, heq⟩ := ih
    simp only [machineRun]
    set c := machineRun m p y w t with hc
    cases h : m.evaln (c.fuel + 1) c.control with
    | none =>
      refine ⟨s, hs, ?_⟩
      rw [step_none m p y w c h]
      rw [heq]
    | some i =>
      have hcs : c.control = s.control := by rw [heq]
      refine ⟨applyInstr p y w s i, Relation.ReflTransGen.tail hs ⟨i, ?_, rfl⟩, ?_⟩
      · rw [← hcs]; exact Nat.Partrec.Code.evaln_sound h
      · rw [step_some m p y w c i h, applyInstr_fuel_zero]
        rw [heq, applyInstr_fuel]
        exact conf_eta _ (applyInstr_fuel_zero _ _ _ _ _)

/-- Stalling: with no value below fuel `f`, the run keeps the configuration and grows fuel. -/
theorem run_stall (m : Machine) (p y : Word) (w : Tape) (t : ℕ) (s : Configuration)
    (hs : machineRun m p y w t = s) (h0 : s.fuel = 0) :
    ∀ f, (∀ f' < f, m.evaln (f' + 1) s.control = none) →
      machineRun m p y w (t + f) = { s with fuel := f } := by
  intro f
  induction f with
  | zero => intro _; simp only [Nat.add_zero, hs]; exact conf_eta s h0
  | succ f ih =>
    intro hf
    have := ih (fun f' hf' => hf f' (by omega))
    rw [← Nat.add_assoc]
    simp only [machineRun]
    rw [this, step_none]
    · simpa using hf f (by omega)

theorem reach_run (m : Machine) (p y : Word) (w : Tape) (s : Configuration)
    (hs : MReach m.eval p y w default s) :
    s.fuel = 0 ∧ ∃ t, machineRun m p y w t = s := by
  induction hs with
  | refl => exact ⟨rfl, 0, rfl⟩
  | @tail b c _ hst ih =>
    obtain ⟨hb0, t, ht⟩ := ih
    obtain ⟨i, hi, rfl⟩ := hst
    refine ⟨applyInstr_fuel_zero _ _ _ _ _, ?_⟩
    have hex : ∃ f, ∃ j, m.evaln (f + 1) b.control = some j := by
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hi
      cases k with
      | zero => simp [Nat.Partrec.Code.evaln] at hk
      | succ k => exact ⟨k, i, hk⟩
    classical
    let f := Nat.find hex
    obtain ⟨j, hj⟩ := Nat.find_spec hex
    have hmin : ∀ f' < f, m.evaln (f' + 1) b.control = none := by
      intro f' hf'
      have := Nat.find_min hex hf'
      cases h : m.evaln (f' + 1) b.control with
      | none => rfl
      | some j' => exact absurd ⟨j', h⟩ this
    have hji : j = i := by
      have := Nat.Partrec.Code.evaln_sound hj
      exact Part.mem_unique this hi
    subst hji
    refine ⟨t + f + 1, ?_⟩
    simp only [machineRun]
    rw [run_stall m p y w t b ht hb0 f hmin, step_some m p y w _ j (by simpa using hj),
      applyInstr_fuel]

/-- Macro semantics: the enumerated set depends only on `m.eval`. -/
theorem enumerated_eq_reach (m : Machine) (p y : Word) (w : Tape) :
    enumerated m p y w = {n | ∃ s, MReach m.eval p y w default s ∧ n ∈ s.printed} := by
  ext n
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs, heq⟩ := run_reach m p y w t
    refine ⟨s, hs, ?_⟩
    unfold stageOutput at ht
    rw [heq] at ht
    exact ht
  · rintro ⟨s, hs, hn⟩
    obtain ⟨_, t, ht⟩ := reach_run m p y w s hs
    exact ⟨t, by unfold stageOutput; rw [ht]; exact hn⟩

/-- Two machines whose macro steps coincide enumerate the same sets. -/
theorem enumerated_eq_of_mstep (m m' : Machine) (p y p' y' : Word) (w : Tape)
    (h : ∀ s s', MStep m.eval p y w s s' ↔ MStep m'.eval p' y' w s s') :
    enumerated m p y w = enumerated m' p' y' w := by
  rw [enumerated_eq_reach, enumerated_eq_reach]
  have : MStep m.eval p y w = MStep m'.eval p' y' w := by
    funext s s'; exact propext (h s s')
  simp only [MReach, this]


def eraseAux (i : ℕ) : ℕ :=
  if i.unpair.1 = 4 then Nat.pair 0 (Nat.pair i.unpair.2.unpair.2 0) else i

theorem eraseAux_primrec : Primrec eraseAux := by
  unfold eraseAux
  refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 4))
    (Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec₂.natPair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.const 0))) Primrec.id

theorem exists_eraseAux_code : ∃ c : Machine, c.eval = fun n => Part.some (eraseAux n) := by
  have h : Nat.Partrec (fun n => Part.some (eraseAux n)) :=
    Partrec.nat_iff.1 eraseAux_primrec.to_comp.partrec
  exact Nat.Partrec.Code.exists_code.1 h

theorem applyInstr_erase (w : Tape) (y : Word) (s : Configuration) (i : ℕ) :
    applyInstr [] y w s (eraseAux i) = applyInstr [] [] w s i := by
  unfold eraseAux
  split_ifs with h
  · unfold applyInstr
    simp only [Nat.unpair_pair, h]
    rfl
  · unfold applyInstr
    dsimp only
    generalize ht : (Nat.unpair i).1 = tg
    rcases tg with _ | _ | _ | _ | _ | tg
    all_goals first | rfl | exact absurd ht h

end EC224D1

open EC224D1 in
theorem solution (p : Machine) :
    ∃ a : Machine, ∀ (y : Word) (w : Tape), enumerated a [] y w = enumerated p [] [] w := by
  obtain ⟨cg, hcg⟩ := exists_eraseAux_code
  refine ⟨Nat.Partrec.Code.comp cg p, fun y w => ?_⟩
  apply enumerated_eq_of_mstep
  intro s s'
  have hev : ∀ n, (Nat.Partrec.Code.comp cg p).eval n = p.eval n >>= fun i => Part.some (eraseAux i) := by
    intro n
    simp only [Nat.Partrec.Code.eval, hcg]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hev] at hj
    obtain ⟨i, hi, hji⟩ := Part.mem_bind_iff.1 hj
    rw [Part.mem_some_iff] at hji
    subst hji
    exact ⟨i, hi, applyInstr_erase w y s i⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨eraseAux i, ?_, (applyInstr_erase w y s i).symm⟩
    rw [hev]
    exact Part.mem_bind_iff.2 ⟨i, hi, Part.mem_some _⟩
