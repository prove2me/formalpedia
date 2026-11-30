-- Prove2me | solution 1 for ChvatalOneHard398.SAT.Bridge.polyTime_of_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:10:43.346085+00:00
-- url     : https://prove2.me/submissions/034d1a3e-ac75-4dc8-8750-e59c730456ae

import Mathlib
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
namespace C398BEnc
open Turing OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OnlineCRS.Combine
  ChvatalOneHard398.SAT.Bridge
abbrev K3 := Option Bool
abbrev K3.a : K3 := none
abbrev K3.b : K3 := some false
abbrev K3.c : K3 := some true
abbrev L2 := Bool
abbrev L2.one : L2 := false
abbrev L2.two : L2 := true
def GE : K3 → Type
  | none => Sym
  | some false => Sym
  | some true => Bool
def encCode : L2 → TM2.Stmt GE L2 (Option Sym)
  | false => .pop K3.a (fun _ o => o)
      (.branch (fun v => v.isSome) (.push K3.b (fun v => v.getD 0) (.goto fun _ => L2.one))
        (.goto fun _ => L2.two))
  | true => .pop K3.b (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push K3.c (fun _ => false) (.push K3.c (fun v => decide (2 ≤ (v.getD 0).val))
          (.push K3.c (fun _ => true) (.push K3.c (fun v => decide ((v.getD 0).val % 2 = 1))
            (.push K3.c (fun _ => true) (.goto fun _ => L2.two))))))
        .halt)
def tmEnc : FinTM2 where
  K := K3
  k₀ := K3.a
  k₁ := K3.c
  Γ := GE
  Λ := L2
  main := L2.one
  σ := Option Sym
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Sym)
  m := encCode
def mkE (x y : List Sym) (z : List Bool) : ∀ k, List (GE k)
  | none => x
  | some false => y
  | some true => z
theorem step1_cons (s : Sym) (x y : List Sym) (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.one, v, mkE (s :: x) y z⟩ =
      some ⟨some L2.one, some s, mkE x (s :: y) z⟩ := by
  have hS : (Function.update (Function.update (mkE (s :: x) y z) K3.a x) K3.b (s :: y) :
      ∀ k, List (GE k)) = mkE x (s :: y) z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem step1_nil (y : List Sym) (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.one, v, mkE [] y z⟩ =
      some ⟨some L2.two, none, mkE [] y z⟩ := by
  have hS : (Function.update (mkE [] y z) K3.a [] : ∀ k, List (GE k)) = mkE [] y z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem step2_cons (s : Sym) (y : List Sym) (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.two, v, mkE [] (s :: y) z⟩ =
      some ⟨some L2.two, some s, mkE [] y (quote (symCode s) ++ z)⟩ := by
  have hS : (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (mkE [] (s :: y) z) K3.b y) K3.c (false :: z)) K3.c
        (decide (2 ≤ s.val) :: false :: z)) K3.c (true :: decide (2 ≤ s.val) :: false :: z)) K3.c
          (decide (s.val % 2 = 1) :: true :: decide (2 ≤ s.val) :: false :: z)) K3.c
            (true :: decide (s.val % 2 = 1) :: true :: decide (2 ≤ s.val) :: false :: z) :
      ∀ k, List (GE k)) = mkE [] y (quote (symCode s) ++ z) := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem step2_nil (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.two, v, mkE [] [] z⟩ =
      some ⟨none, none, mkE [] [] z⟩ := by
  have hS : (Function.update (mkE [] [] z) K3.b [] : ∀ k, List (GE k)) = mkE [] [] z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
open StateTransition
def ofStep {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl _⟩
def tr' {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₂ + m₁) :=
  EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂
def mono' {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩
def castE {α : Type} {f : α → Option α} {a a' : α} {b b' : Option α} {m : ℕ}
    (ha : a = a') (hb : b = b') (h : EvalsToInTime f a b m) : EvalsToInTime f a' b' m := by
  subst ha; subst hb; exact h
def castT {tm : FinTM2} {l l' : List (tm.Γ tm.k₀)} {o o' : Option (List (tm.Γ tm.k₁))} {m : ℕ}
    (hl : l = l') (ho : o = o') (h : TM2OutputsInTime tm l o m) : TM2OutputsInTime tm l' o' m := by
  subst hl; subst ho; exact h
theorem encodeList_append (l₁ l₂ : List Sym) :
    encodeList symCode (l₁ ++ l₂) = encodeList symCode l₁ ++ encodeList symCode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons s l ih => simp [encodeList, ih]
def run1 (x y : List Sym) (z : List Bool) (v : Option Sym) :
    EvalsToInTime (TM2.step encCode) ⟨some L2.one, v, mkE x y z⟩
      (some ⟨some L2.two, none, mkE [] (x.reverse ++ y) z⟩) (x.length + 1) := by
  induction x generalizing y v with
  | nil => exact ofStep (step1_nil y z v)
  | cons s x ih =>
    have h := tr' (ofStep (step1_cons s x y z v)) (ih (s :: y) (some s))
    have e : x.reverse ++ s :: y = (s :: x).reverse ++ y := by simp
    rw [e] at h
    exact h
def run2 (y : List Sym) (z : List Bool) (v : Option Sym) :
    EvalsToInTime (TM2.step encCode) ⟨some L2.two, v, mkE [] y z⟩
      (some ⟨none, none, mkE [] [] (encodeList symCode y.reverse ++ z)⟩) (y.length + 1) := by
  induction y generalizing z v with
  | nil => exact ofStep (step2_nil z v)
  | cons s y ih =>
    have h := tr' (ofStep (step2_cons s y z v)) (ih (quote (symCode s) ++ z) (some s))
    have e : encodeList symCode y.reverse ++ (quote (symCode s) ++ z) =
        encodeList symCode (s :: y).reverse ++ z := by
      simp [encodeList_append, encodeList]
    rw [e] at h
    exact h
theorem initE (x : List Sym) : initList tmEnc x = ⟨some L2.one, none, mkE x [] []⟩ := by
  show (⟨_, _, _⟩ : tmEnc.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
theorem haltE (z : List Bool) : haltList tmEnc z = ⟨none, none, mkE [] [] z⟩ := by
  show (⟨_, _, _⟩ : tmEnc.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
def encRun (x : List Sym) :
    TM2OutputsInTime tmEnc x (some (encodeList symCode x)) (x.length + 1 + (x.length + 1)) := by
  have h := tr' (run1 x [] [] none) (run2 (x.reverse ++ []) [] none)
  rw [List.append_nil, List.append_nil, List.reverse_reverse, List.length_reverse] at h
  unfold TM2OutputsInTime
  exact castE (initE x).symm (congrArg some (haltE _).symm) h
noncomputable def encComputable {α : Type} (ea : α → List Sym) :
    TM2ComputableInPolyTime ea (Coding.encode : Coded ea → List Bool) (fun a => (⟨a⟩ : Coded ea)) where
  tm := tmEnc
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Bool
  time := 2 * Polynomial.X + 2
  outputsFun a := by
    have h := encRun (ea a)
    have hm : (ea a).length + 1 + ((ea a).length + 1) ≤
        (2 * Polynomial.X + 2 : Polynomial ℕ).eval (ea a).length := by
      simp; omega
    exact castT (List.map_id _).symm (congrArg some (List.map_id _).symm) (mono' h hm)
def GD : K3 → Type
  | none => Bool
  | some false => Sym
  | some true => Sym
def decS (b1 b2 : Option Bool) : Sym :=
  (if b1 = some true then 1 else 0) + (if b2 = some true then 2 else 0)
theorem decS_spec (s : Sym) :
    decS (some (decide (s.val % 2 = 1))) (some (decide (2 ≤ s.val))) = s := by
  revert s; decide
abbrev SD := Option Bool × Option Bool × Option Sym
def decCode : L2 → TM2.Stmt GD L2 SD
  | false => .pop K3.a (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.pop K3.a (fun v o => (o, v.2)) (.pop K3.a (fun v _ => v)
          (.pop K3.a (fun v o => (v.1, o, v.2.2)) (.pop K3.a (fun v _ => v)
            (.push K3.b (fun v => decS v.1 v.2.1)
              (.load (fun _ => (none, none, none)) (.goto fun _ => L2.one)))))))
        (.goto fun _ => L2.two))
  | true => .pop K3.b (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome) (.push K3.c (fun v => v.2.2.getD 0) (.goto fun _ => L2.two))
        .halt)
def tmDec : FinTM2 where
  K := K3
  k₀ := K3.a
  k₁ := K3.c
  Γ := GD
  Λ := L2
  main := L2.one
  σ := SD
  initialState := (none, none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := decCode
def mkD (x : List Bool) (y z : List Sym) : ∀ k, List (GD k)
  | none => x
  | some false => y
  | some true => z
theorem d1_cons (s : Sym) (x y z : List Sym) :
    TM2.step decCode ⟨some L2.one, (none, none, none), mkD (encodeList symCode (s :: x)) y z⟩ =
      some ⟨some L2.one, (none, none, none), mkD (encodeList symCode x) (s :: y) z⟩ := by
  have hS : (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (mkD (encodeList symCode (s :: x)) y z) K3.a
        (decide (s.val % 2 = 1) :: true :: decide (2 ≤ s.val) :: false :: encodeList symCode x))
        K3.a (true :: decide (2 ≤ s.val) :: false :: encodeList symCode x))
        K3.a (decide (2 ≤ s.val) :: false :: encodeList symCode x))
        K3.a (false :: encodeList symCode x)) K3.a (encodeList symCode x)) K3.b
        (decS (some (decide (s.val % 2 = 1))) (some (decide (2 ≤ s.val))) :: y) :
      ∀ k, List (GD k)) = mkD (encodeList symCode x) (s :: y) z := by
    funext k
    rcases k with _ | _ | _
    · rfl
    · exact congrArg (· :: y) (decS_spec s)
    · rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem d1_nil (y z : List Sym) :
    TM2.step decCode ⟨some L2.one, (none, none, none), mkD [] y z⟩ =
      some ⟨some L2.two, (none, none, none), mkD [] y z⟩ := by
  have hS : (Function.update (mkD [] y z) K3.a [] : ∀ k, List (GD k)) = mkD [] y z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem d2_cons (s : Sym) (y z : List Sym) (o : Option Sym) :
    TM2.step decCode ⟨some L2.two, (none, none, o), mkD [] (s :: y) z⟩ =
      some ⟨some L2.two, (none, none, some s), mkD [] y (s :: z)⟩ := by
  have hS : (Function.update (Function.update (mkD [] (s :: y) z) K3.b y) K3.c (s :: z) :
      ∀ k, List (GD k)) = mkD [] y (s :: z) := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem d2_nil (z : List Sym) (o : Option Sym) :
    TM2.step decCode ⟨some L2.two, (none, none, o), mkD [] [] z⟩ =
      some ⟨none, (none, none, none), mkD [] [] z⟩ := by
  have hS : (Function.update (mkD [] [] z) K3.b [] : ∀ k, List (GD k)) = mkD [] [] z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
def drun1 (x y z : List Sym) :
    EvalsToInTime (TM2.step decCode) ⟨some L2.one, (none, none, none), mkD (encodeList symCode x) y z⟩
      (some ⟨some L2.two, (none, none, none), mkD [] (x.reverse ++ y) z⟩) (x.length + 1) := by
  induction x generalizing y with
  | nil => exact ofStep (d1_nil y z)
  | cons s x ih =>
    have h := tr' (ofStep (d1_cons s x y z)) (ih (s :: y))
    have e : x.reverse ++ s :: y = (s :: x).reverse ++ y := by simp
    rw [e] at h
    exact h
def drun2 (y z : List Sym) (o : Option Sym) :
    EvalsToInTime (TM2.step decCode) ⟨some L2.two, (none, none, o), mkD [] y z⟩
      (some ⟨none, (none, none, none), mkD [] [] (y.reverse ++ z)⟩) (y.length + 1) := by
  induction y generalizing z o with
  | nil => exact ofStep (d2_nil z o)
  | cons s y ih =>
    have h := tr' (ofStep (d2_cons s y z o)) (ih (s :: z) (some s))
    have e : y.reverse ++ s :: z = (s :: y).reverse ++ z := by simp
    rw [e] at h
    exact h
theorem initD (x : List Bool) : initList tmDec x = ⟨some L2.one, (none, none, none), mkD x [] []⟩ := by
  show (⟨_, _, _⟩ : tmDec.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
theorem haltD (z : List Sym) : haltList tmDec z = ⟨none, (none, none, none), mkD [] [] z⟩ := by
  show (⟨_, _, _⟩ : tmDec.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
def decRun (x : List Sym) :
    TM2OutputsInTime tmDec (encodeList symCode x) (some x) (x.length + 1 + (x.length + 1)) := by
  have h := tr' (drun1 x [] []) (drun2 (x.reverse ++ []) [] none)
  rw [List.append_nil, List.append_nil, List.reverse_reverse, List.length_reverse] at h
  unfold TM2OutputsInTime
  exact castE (initD _).symm (congrArg some (haltD _).symm) h
theorem encodeList_symCode_length (w : List Sym) :
    (encodeList symCode w).length = 5 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have : (quote (symCode x)).length = 5 := by revert x; decide
    simp only [encodeList, List.length_append, ih, List.length_cons, this]
    omega
noncomputable def decComputable {β : Type} (eb : β → List Sym) :
    TM2ComputableInPolyTime (Coding.encode : Coded eb → List Bool) eb Coded.val where
  tm := tmDec
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Sym
  time := 2 * Polynomial.X + 2
  outputsFun y := by
    have h := decRun (eb y.val)
    have hl : (Coding.encode y).length = 5 * (eb y.val).length :=
      encodeList_symCode_length (eb y.val)
    have hm : (eb y.val).length + 1 + ((eb y.val).length + 1) ≤
        (2 * Polynomial.X + 2 : Polynomial ℕ).eval (Coding.encode y).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    exact castT (List.map_id _).symm (congrArg some (List.map_id _).symm) (mono' h hm)
end C398BEnc
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
  ChvatalOneHard398.SAT ChvatalOneHard398.SAT.Bridge
theorem solution {α β : Type} {ea : α → List Sym} {eb : β → List Sym} {f : α → β}
    (h : Poly (fun x : Coded ea => (⟨f x.val⟩ : Coded eb))) : PolyTime ea eb f := by
  obtain ⟨h12⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    (C398BEnc.encComputable ea) h.program.stock
  obtain ⟨h123⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime h12
    (C398BEnc.decComputable eb)
  exact ⟨h123⟩
