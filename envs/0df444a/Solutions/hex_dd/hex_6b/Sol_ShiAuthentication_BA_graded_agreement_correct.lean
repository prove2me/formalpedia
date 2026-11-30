-- Prove2me | solution 1 for ShiAuthentication.BA.graded_agreement_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:18.712462+00:00
-- url     : https://prove2.me/submissions/ba30c101-0a47-4000-aa18-332b4653e689

import Definitions.hex_15.hex_28.Def_ShiAuthentication_BA_Generic

set_option autoImplicit false



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

inductive Sub : Msg → Msg → Prop
  | refl (m : Msg) : Sub m m
  | consL {a b m : Msg} : Sub m a → Sub m (.cons a b)
  | consR {a b m : Msg} : Sub m b → Sub m (.cons a b)
  | sig {k : ℕ} {a m : Msg} : Sub m a → Sub m (.sig k a)

inductive SubExpr : Expr → Expr → Prop
  | refl (e : Expr) : SubExpr e e
  | consL {a b e : Expr} : SubExpr e a → SubExpr e (.cons a b)
  | consR {a b e : Expr} : SubExpr e b → SubExpr e (.cons a b)
  | fst {a e : Expr} : SubExpr e a → SubExpr e (.fst a)
  | snd {a e : Expr} : SubExpr e a → SubExpr e (.snd a)
  | body {a e : Expr} : SubExpr e a → SubExpr e (.body a)
  | signOwn {a e : Expr} : SubExpr e a → SubExpr e (.signOwn a)

variable {n : ℕ}

def OwnSigned {O : Type} (P : Protocol O) (s : Setup n) (tr : Trace n) (h : Fin n) (r : ℕ)
    (w : Msg) : Prop :=
  ∃ (k : ℕ) (e : Expr), (P.send (s.init h) (viewAt tr h r)).getD k none = some e ∧
    ∃ a : Expr, SubExpr (.signOwn a) e ∧ Expr.eval (s.vk h) (viewAt tr h r) a = w

def row (tr : Trace n) (p : Fin n) (r : ℕ) : List (Option Msg) :=
  (List.finRange n).map fun i => tr r i p

def cctx (s : Setup n) (proto phase call : ℕ) : Msg :=
  listMsg [.num s.session, .num proto,
    (match s.sender.map Fin.val with | none => .nil | some x => .cons (.num x) .nil),
    .num phase, .num call,
    graphMsg (match s.mode with
      | .publicGraph => some s.edgeList
      | .localTables => none)]

theorem callCtx_init (s : Setup n) (h : Fin n) (proto phase call : ℕ) :
    callCtx (s.init h) proto phase call = cctx s proto phase call := by
  cases s with
  | mk session κ t mode G vk input sender F =>
    cases mode <;> cases sender <;> rfl

def fwdMsg (I : LocalInit) (ctx : Msg) (b : Bool) (rcv0 : List (Option Msg)) : Msg :=
  .cons (listMsg ((List.range I.n).map fun x =>
      if x = I.self then directMsg ctx I.self I.ownKey b
      else if (directRec I ctx b rcv0 x).isSome then (rcv0.getD x none).getD .nil else .nil))
    (listMsg (I.table.map fun e => .cons (.num e.1) (.key e.2)))

def fv (s : Setup n) (tr : Trace n) (h : Fin n) : View := viewAt tr h (5 * (s.t + 1))

def cur (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n) (j : ℕ) : Bool :=
  Gen.baBit mm (s.init h) (fv s tr h) j

def gba (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n) (j : ℕ) :
    Bool × Bool :=
  Gen.gbaResult mm (s.init h) 2 j (cur mm s tr h j) (fv s tr h) (5 * j)

def callBit (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n) (j call : ℕ) :
    Bool :=
  if call = 0 then cur mm s tr h j
  else (Gen.gbaFirst mm (s.init h) 2 j (cur mm s tr h j) (fv s tr h) (5 * j)).1

def confRes (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (ctx : Msg) (r0 : ℕ)
    (β : Fin n → Bool) (p : Fin n) : Option Bool :=
  Gen.confirmResult mm (s.init p) ctx (β p) (row tr p r0) (row tr p (r0 + 1))

def CallOK (s : Setup n) (tr : Trace n) (ctx : Msg) (r0 : ℕ) (β : Fin n → Bool) : Prop :=
  (∀ i : Fin n, i ∉ s.F → ∀ k : Fin n, tr r0 i k = some (directMsg ctx i.val (s.vk i) (β i))) ∧
  (∀ i : Fin n, i ∉ s.F → ∀ k : Fin n,
      tr (r0 + 1) i k = some (fwdMsg (s.init i) ctx (β i) (row tr i r0))) ∧
  (∀ x : Fin n, x ∉ s.F → ∀ p : Fin n, p ∉ s.F → ∀ (i : Fin n) (r : ℕ) (m : Msg),
      (r = r0 ∨ r = r0 + 1) → tr r i p = some m → ∀ b' : Bool,
      Sub (.sig (s.vk x) (payload ctx x.val (s.vk x) b')) m → b' = β x)

theorem length_viewAt (tr : Trace n) (j : Fin n) (r : ℕ) : (viewAt tr j r).length = r := by
  simp [viewAt]

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

theorem Sub.trans' {a b c : Msg} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  induction h2 with
  | refl => exact h1
  | consL _ ih => exact Sub.consL (ih h1)
  | consR _ ih => exact Sub.consR (ih h1)
  | sig _ ih => exact Sub.sig (ih h1)

theorem Sub.sig_num {k : ℕ} {w : Msg} {x : ℕ} : ¬ Sub (.sig k w) (.num x) := by
  intro h; cases h

theorem Sub.sig_key {k : ℕ} {w : Msg} {x : ℕ} : ¬ Sub (.sig k w) (.key x) := by
  intro h; cases h

theorem Sub.sig_nil {k : ℕ} {w : Msg} : ¬ Sub (.sig k w) .nil := by
  intro h; cases h

theorem Sub.cons_inv {m a b : Msg} (h : Sub m (.cons a b)) :
    m = .cons a b ∨ Sub m a ∨ Sub m b := by
  cases h with
  | refl => exact Or.inl rfl
  | consL h => exact Or.inr (Or.inl h)
  | consR h => exact Or.inr (Or.inr h)

theorem Sub.sig_inv {m a : Msg} {k : ℕ} (h : Sub m (.sig k a)) :
    m = .sig k a ∨ Sub m a := by
  cases h with
  | refl => exact Or.inl rfl
  | sig h => exact Or.inr h

theorem eval_sig_sub (own : ℕ) (v : View) (e : Expr) (k : ℕ) (w : Msg)
    (h : Sub (.sig k w) (Expr.eval own v e)) :
    (∃ a : Expr, SubExpr (.signOwn a) e ∧ k = own ∧ w = Expr.eval own v a) ∨
    (∃ (r i : ℕ) (m : Msg), (v.getD r []).getD i none = some m ∧ Sub (.sig k w) m) := by
  induction e with
  | num x => exact absurd h Sub.sig_num
  | key x => exact absurd h Sub.sig_key
  | nil => exact absurd h Sub.sig_nil
  | cons a b iha ihb =>
    simp only [Expr.eval] at h
    rcases Sub.cons_inv h with h' | h' | h'
    · cases h'
    · rcases iha h' with ⟨a', ha', hk, hw⟩ | hr
      · exact Or.inl ⟨a', SubExpr.consL ha', hk, hw⟩
      · exact Or.inr hr
    · rcases ihb h' with ⟨a', ha', hk, hw⟩ | hr
      · exact Or.inl ⟨a', SubExpr.consR ha', hk, hw⟩
      · exact Or.inr hr
  | recv r i =>
    simp only [Expr.eval] at h
    cases hm : (v.getD r []).getD i none with
    | none => rw [hm] at h; exact absurd h Sub.sig_nil
    | some m => rw [hm] at h; exact Or.inr ⟨r, i, m, hm, h⟩
  | fst a iha =>
    simp only [Expr.eval] at h
    split at h
    · rename_i x y hxy
      rcases iha (by rw [hxy]; exact Sub.consL h) with ⟨a', ha', hk, hw⟩ | hr
      · exact Or.inl ⟨a', SubExpr.fst ha', hk, hw⟩
      · exact Or.inr hr
    · exact absurd h Sub.sig_nil
  | snd a iha =>
    simp only [Expr.eval] at h
    split at h
    · rename_i x y hxy
      rcases iha (by rw [hxy]; exact Sub.consR h) with ⟨a', ha', hk, hw⟩ | hr
      · exact Or.inl ⟨a', SubExpr.snd ha', hk, hw⟩
      · exact Or.inr hr
    · exact absurd h Sub.sig_nil
  | body a iha =>
    simp only [Expr.eval] at h
    split at h
    · rename_i k' m hm
      rcases iha (by rw [hm]; exact Sub.sig h) with ⟨a', ha', hk, hw⟩ | hr
      · exact Or.inl ⟨a', SubExpr.body ha', hk, hw⟩
      · exact Or.inr hr
    · exact absurd h Sub.sig_nil
  | signOwn a iha =>
    simp only [Expr.eval] at h
    rcases Sub.sig_inv h with h' | h'
    · cases h'
      exact Or.inl ⟨a, SubExpr.refl _, rfl, rfl⟩
    · rcases iha h' with ⟨a', ha', hk, hw⟩ | hr
      · exact Or.inl ⟨a', SubExpr.signOwn ha', hk, hw⟩
      · exact Or.inr hr

theorem derivable_sig_sub (cap : ℕ → Prop) (K : Set Msg) (m : Msg) (hd : Derivable cap K m)
    (k : ℕ) (w : Msg) (hk : ¬ cap k) (h : Sub (.sig k w) m) :
    ∃ m' ∈ K, Sub (.sig k w) m' := by
  induction hd with
  | known hm => exact ⟨_, hm, h⟩
  | num x => exact absurd h Sub.sig_num
  | key x => exact absurd h Sub.sig_key
  | nil => exact absurd h Sub.sig_nil
  | cons _ _ iha ihb =>
    rcases Sub.cons_inv h with h' | h' | h'
    · cases h'
    · exact iha h'
    · exact ihb h'
  | fst _ ih => exact ih (Sub.consL h)
  | snd _ ih => exact ih (Sub.consR h)
  | body _ ih => exact ih (Sub.sig h)
  | sign hc _ ih =>
    rcases Sub.sig_inv h with h' | h'
    · cases h'; exact absurd hc hk
    · exact ih h'

theorem viewAt_getD_getD {n : ℕ} (tr : Trace n) (p : Fin n) (R r i : ℕ) (m : Msg)
    (h : ((viewAt tr p R).getD r []).getD i none = some m) :
    r < R ∧ ∃ i' : Fin n, i'.val = i ∧ tr r i' p = some m := by
  by_cases hr : r < R
  · have hrow : (viewAt tr p R).getD r [] = (List.finRange n).map fun i' => tr r i' p := by
      simp [viewAt, List.getD_eq_getElem?_getD, hr]
    rw [hrow] at h
    by_cases hi : i < n
    · refine ⟨hr, ⟨i, hi⟩, rfl, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hi] using h
    · simp [List.getD_eq_getElem?_getD, hi] at h
  · have : (viewAt tr p R).getD r [] = [] := by
      simp [viewAt, List.getD_eq_getElem?_getD, hr]
    rw [this] at h
    simp at h

theorem sig_provenance {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n)
    (hvk : Function.Injective s.vk) (tr : Trace n) (hrun : IsRun P s tr) (h : Fin n)
    (hh : h ∉ s.F) (r : ℕ) (i j : Fin n) (hij : i ∉ s.F ∨ j ∉ s.F) (m : Msg)
    (hm : tr r i j = some m) (w : Msg) (hw : Sub (.sig (s.vk h) w) m) :
    ∃ r' ≤ r, OwnSigned P s tr h r' w := by
  induction r using Nat.strong_induction_on generalizing i j m with
  | _ r ih =>
    have honest : ∀ (i j : Fin n) (m : Msg), i ∉ s.F → tr r i j = some m →
        Sub (.sig (s.vk h) w) m → ∃ r' ≤ r, OwnSigned P s tr h r' w := by
      intro i j m hi hm hw
      rw [hrun.1 r i j hi] at hm
      simp only [honestMsg, Option.map_eq_some_iff] at hm
      obtain ⟨e, he, rfl⟩ := hm
      rcases eval_sig_sub _ _ e _ _ hw with ⟨a, ha, hk, hwa⟩ | ⟨r'', i'', m', hm', hsub⟩
      · have : h = i := hvk hk
        subst this
        exact ⟨r, le_rfl, j.val, e, he, a, ha, hwa.symm⟩
      · obtain ⟨hr'', i', -, htr⟩ := viewAt_getD_getD tr i r r'' i'' m' hm'
        obtain ⟨r', hr', hown⟩ := ih r'' hr'' i' i (Or.inr hi) m' htr hsub
        exact ⟨r', le_trans hr' hr''.le, hown⟩
    by_cases hi : i ∉ s.F
    · exact honest i j m hi hm hw
    · have hj : j ∉ s.F := hij.resolve_left hi
      have hd := hrun.2 r i j (not_not.1 hi) hj m hm
      have hcap : ¬ advCap s (s.vk h) := fun hc => hc h hh rfl
      obtain ⟨m', hm', hsub⟩ := derivable_sig_sub _ _ _ hd _ _ hcap hw
      obtain ⟨r'', hr'', i'', hi'', j'', htr⟩ := hm'
      rcases Nat.lt_or_ge r'' r with hlt | hge
      · obtain ⟨r', hr', hown⟩ := ih r'' hlt i'' j'' (Or.inl hi'') m' htr hsub
        exact ⟨r', le_trans hr' hr'', hown⟩
      · have : r'' = r := le_antisymm hr'' hge
        subst this
        exact honest i'' j'' m' hi'' htr hsub

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

variable {n : ℕ}

theorem viewAt_getD (tr : Trace n) (p : Fin n) (R r : ℕ) (hr : r < R) :
    (viewAt tr p R).getD r [] = row tr p r := by
  unfold viewAt row
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp

def AgreeBelow (v v' : View) (K : ℕ) : Prop := ∀ r < K, v.getD r [] = v'.getD r []

theorem gbaFirst_congr (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (proto phase : ℕ) (x : Bool)
    (v v' : View) (r0 : ℕ) (h : AgreeBelow v v' (r0 + 2)) :
    Gen.gbaFirst mm I proto phase x v r0 = Gen.gbaFirst mm I proto phase x v' r0 := by
  unfold Gen.gbaFirst
  rw [h r0 (by omega), h (r0 + 1) (by omega)]

theorem gbaResult_congr (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (proto phase : ℕ) (x : Bool)
    (v v' : View) (r0 : ℕ) (h : AgreeBelow v v' (r0 + 4)) :
    Gen.gbaResult mm I proto phase x v r0 = Gen.gbaResult mm I proto phase x v' r0 := by
  unfold Gen.gbaResult
  rw [gbaFirst_congr mm I proto phase x v v' r0 (fun r hr => h r (by omega)),
    h (r0 + 2) (by omega), h (r0 + 3) (by omega)]

theorem baBit_congr (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (v v' : View) :
    ∀ j, AgreeBelow v v' (5 * j) → Gen.baBit mm I v j = Gen.baBit mm I v' j
  | 0, _ => rfl
  | j + 1, h => by
    have hj : AgreeBelow v v' (5 * j) := fun r hr => h r (by omega)
    simp only [Gen.baBit]
    rw [baBit_congr mm I v v' j hj,
      gbaResult_congr mm I 2 j _ v v' (5 * j) (fun r hr => h r (by omega)),
      h (5 * j + 4) (by omega)]

theorem agree_viewAt (tr : Trace n) (p : Fin n) (R R' K : ℕ) (hR : K ≤ R) (hR' : K ≤ R') :
    AgreeBelow (viewAt tr p R) (viewAt tr p R') K := by
  intro r hr
  rw [viewAt_getD tr p R r (by omega), viewAt_getD tr p R' r (by omega)]

theorem baBit_viewAt (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n)
    (j r : ℕ) (hr : 5 * j ≤ r) (hj : j ≤ s.t + 1) :
    Gen.baBit mm (s.init h) (viewAt tr h r) j = cur mm s tr h j := by
  unfold cur fv
  exact baBit_congr mm _ _ _ j (agree_viewAt tr h _ _ _ hr (by omega))

theorem gbaFirst_viewAt (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n)
    (j r : ℕ) (x : Bool) (hr : 5 * j + 2 ≤ r) (hj : j ≤ s.t) :
    Gen.gbaFirst mm (s.init h) 2 j x (viewAt tr h r) (5 * j) =
      Gen.gbaFirst mm (s.init h) 2 j x (fv s tr h) (5 * j) := by
  unfold fv
  exact gbaFirst_congr mm _ 2 j x _ _ _ (agree_viewAt tr h _ _ _ hr (by omega))

theorem gbaResult_viewAt (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n)
    (j r : ℕ) (x : Bool) (hr : 5 * j + 4 ≤ r) (hj : j ≤ s.t) :
    Gen.gbaResult mm (s.init h) 2 j x (viewAt tr h r) (5 * j) =
      Gen.gbaResult mm (s.init h) 2 j x (fv s tr h) (5 * j) := by
  unfold fv
  exact gbaResult_congr mm _ 2 j x _ _ _ (agree_viewAt tr h _ _ _ hr (by omega))

theorem fv_getD (s : Setup n) (tr : Trace n) (h : Fin n) (r : ℕ) (hr : r < 5 * (s.t + 1)) :
    (fv s tr h).getD r [] = row tr h r := viewAt_getD tr h _ r hr

theorem callBit_one (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n) (j : ℕ)
    (hj : j ≤ s.t) :
    callBit mm s tr h j 1 =
      (confRes mm s tr (cctx s 2 j 0) (5 * j) (fun h' => callBit mm s tr h' j 0) h).getD false := by
  unfold callBit confRes Gen.gbaFirst
  simp only [one_ne_zero, if_false]
  rw [fv_getD s tr h (5 * j) (by omega), fv_getD s tr h (5 * j + 1) (by omega), callCtx_init]
  simp

theorem gba_eq (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n) (j : ℕ)
    (hj : j ≤ s.t) :
    gba mm s tr h j =
      ((confRes mm s tr (cctx s 2 j 1) (5 * j + 2) (fun h' => callBit mm s tr h' j 1) h).getD true,
        decide (confRes mm s tr (cctx s 2 j 0) (5 * j) (fun h' => callBit mm s tr h' j 0) h =
            some false) ||
          decide (confRes mm s tr (cctx s 2 j 1) (5 * j + 2) (fun h' => callBit mm s tr h' j 1) h =
            some true)) := by
  unfold gba callBit confRes Gen.gbaResult Gen.gbaFirst
  simp only [one_ne_zero, if_false]
  rw [fv_getD s tr h (5 * j) (by omega), fv_getD s tr h (5 * j + 1) (by omega),
    fv_getD s tr h (5 * j + 2) (by omega), fv_getD s tr h (5 * j + 3) (by omega),
    callCtx_init, callCtx_init]
  simp

theorem cur_succ (mm : Finset (ℕ × ℕ) → ℕ) (s : Setup n) (tr : Trace n) (h : Fin n) (j : ℕ)
    (hj : j ≤ s.t) (hjn : j < n) :
    cur mm s tr h (j + 1) =
      if (gba mm s tr h j).2 then (gba mm s tr h j).1
      else if h.val = j then (gba mm s tr h j).1
      else kingBit (tr (5 * j + 4) ⟨j, hjn⟩ h) := by
  have hrow : ((fv s tr h).getD (5 * j + 4) []).getD j none = tr (5 * j + 4) ⟨j, hjn⟩ h := by
    rw [fv_getD s tr h _ (by omega)]
    unfold row
    rw [List.getD_eq_getElem _ _ (by simpa using hjn)]
    simp
  unfold cur gba
  conv_lhs => rw [Gen.baBit]
  rw [hrow]
  rfl

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

def noSig : Msg → Bool
  | .num _ => true
  | .key _ => true
  | .sig _ _ => false
  | .nil => true
  | .cons a b => noSig a && noSig b

theorem eval_ofPlain (own : ℕ) (v : View) : ∀ m : Msg, noSig m = true →
    Expr.eval own v (Expr.ofPlain m) = m
  | .num _, _ => rfl
  | .key _, _ => rfl
  | .nil, _ => rfl
  | .cons a b, h => by
    simp only [noSig, Bool.and_eq_true] at h
    simp only [Expr.ofPlain, Expr.eval, eval_ofPlain own v a h.1, eval_ofPlain own v b h.2]

theorem noSig_listMsg (l : List Msg) : noSig (listMsg l) = l.all noSig := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listMsg, noSig] at ih ⊢; try rw [← ih]

theorem eval_listExpr (own : ℕ) (v : View) (l : List Expr) :
    Expr.eval own v (listExpr l) = listMsg (l.map (Expr.eval own v)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listExpr, List.foldr_cons, Expr.eval, List.map_cons, listMsg] at ih ⊢; rw [ih]

theorem noSig_graphMsg (g : Option (List (ℕ × ℕ))) : noSig (graphMsg g) = true := by
  cases g with
  | none => rfl
  | some es =>
    simp only [graphMsg, noSig, noSig_listMsg, Bool.true_and, List.all_map]
    simp [Function.comp_def, noSig]

theorem noSig_cctx {n : ℕ} (s : Setup n) (proto phase call : ℕ) :
    noSig (cctx s proto phase call) = true := by
  unfold cctx
  simp only [noSig_listMsg, List.all_cons, List.all_nil, noSig_graphMsg, Bool.and_true]
  cases s.sender.map Fin.val <;> rfl

theorem noSig_payload (ctx : Msg) (h : noSig ctx = true) (x k : ℕ) (b : Bool) :
    noSig (payload ctx x k b) = true := by
  unfold payload
  simp [noSig_listMsg, h, noSig]

theorem eval_directExpr (own : ℕ) (v : View) (ctx : Msg) (h : noSig ctx = true) (x : ℕ) (b : Bool) :
    Expr.eval own v (directExpr ctx x own b) = directMsg ctx x own b := by
  unfold directExpr directMsg
  rw [eval_listExpr]
  simp only [List.map_cons, List.map_nil, Expr.eval, eval_ofPlain own v _ (noSig_payload ctx h x own b)]

theorem honest_send_eq (mm : Finset (ℕ × ℕ) → ℕ) {n t : ℕ} (mode : Knowledge) (G : AuthGraph n)
    (vk : Fin n → ℕ) (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun (Gen.PiBA mm) (baSetup mode G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (r : ℕ) (k : Fin n) :
    tr r i k = (((Gen.PiBA mm).send ((baSetup mode G t vk b F session κ).init i)
      (viewAt tr i r)).getD k.val none).map (Expr.eval (vk i) (viewAt tr i r)) :=
  hrun.1 r i k hi

theorem piBA_send_lt (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (v : View)
    (h : v.length < 5 * (I.t + 1)) :
    (Gen.PiBA mm).send I v =
      if v.length % 5 < 4 then Gen.gbaSend mm I 2 (v.length / 5) (Gen.baBit mm I v (v.length / 5)) v
          (5 * (v.length / 5)) (v.length % 5)
      else if I.self = v.length / 5 then
        List.replicate I.n (some (Expr.num (bitNum (Gen.gbaResult mm I 2 (v.length / 5)
          (Gen.baBit mm I v (v.length / 5)) v (5 * (v.length / 5))).1)))
      else [] := by
  simp only [Gen.PiBA, if_pos h]

theorem getD_replicate_some {α : Type} (m : ℕ) (a : α) (k : ℕ) (hk : k < m) :
    (List.replicate m (some a)).getD k none = some a := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem send_direct (mm : Finset (ℕ × ℕ) → ℕ) {n t : ℕ} (mode : Knowledge) (G : AuthGraph n)
    (vk : Fin n → ℕ) (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun (Gen.PiBA mm) (baSetup mode G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (j call : ℕ) (hj : j ≤ t) (hcall : call ≤ 1) (k : Fin n) :
    tr (5 * j + 2 * call) i k =
      some (directMsg (cctx (baSetup mode G t vk b F session κ) 2 j call) i.val (vk i)
        (callBit mm (baSetup mode G t vk b F session κ) tr i j call)) := by
  set s := baSetup mode G t vk b F session κ with hs
  have hst : s.t = t := rfl
  have hI_t : (s.init i).t = t := rfl
  have hI_n : (s.init i).n = n := rfl
  have hI_own : (s.init i).ownKey = vk i := rfl
  have hI_self : (s.init i).self = i.val := rfl
  rw [honest_send_eq mm mode G vk b F session κ tr hrun i hi]
  have hlen := length_viewAt tr i (5 * j + 2 * call)
  rw [piBA_send_lt mm _ _ (by rw [hlen, hI_t]; omega), hlen]
  have hdiv : (5 * j + 2 * call) / 5 = j := by omega
  have hmod : (5 * j + 2 * call) % 5 = 2 * call := by omega
  rw [hdiv, hmod, if_pos (by omega)]
  rw [baBit_viewAt mm s tr i j _ (by omega) (by omega)]
  obtain rfl | rfl : call = 0 ∨ call = 1 := by omega
  · simp only [Gen.gbaSend, mul_zero, add_zero, if_pos (show (0:ℕ) < 2 by omega), confirmSend,
      if_true]
    rw [hI_n, getD_replicate_some _ _ _ k.isLt, Option.map_some, callCtx_init, hI_own, hI_self,
      eval_directExpr _ _ _ (noSig_cctx _ _ _ _)]
    rfl
  · simp only [Gen.gbaSend, mul_one, if_neg (show ¬ (2:ℕ) < 2 by omega),
      if_pos (show (2:ℕ) < 4 by omega), Nat.sub_self, confirmSend, if_true]
    rw [hI_n, getD_replicate_some _ _ _ k.isLt, Option.map_some, callCtx_init, hI_own, hI_self,
      eval_directExpr _ _ _ (noSig_cctx _ _ _ _),
      gbaFirst_viewAt mm s tr i j _ _ (by omega) hj]
    rfl

theorem eval_confirmSend_one (I : LocalInit) (ctx : Msg) (hctx : noSig ctx = true) (b : Bool)
    (v : View) (r0 : ℕ) (k : ℕ) (hk : k < I.n) :
    ((confirmSend I ctx b v r0 1).getD k none).map (Expr.eval I.ownKey v) =
      some (fwdMsg I ctx b (v.getD r0 [])) := by
  simp only [confirmSend, one_ne_zero, if_false]
  rw [getD_replicate_some _ _ _ hk, Option.map_some]
  congr 1
  simp only [Expr.eval, fwdMsg, eval_listExpr, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    split_ifs with h1 h2
    · exact eval_directExpr _ _ _ hctx _ _
    · rfl
    · rfl

theorem send_fwd (mm : Finset (ℕ × ℕ) → ℕ) {n t : ℕ} (mode : Knowledge) (G : AuthGraph n)
    (vk : Fin n → ℕ) (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun (Gen.PiBA mm) (baSetup mode G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (j call : ℕ) (hj : j ≤ t) (hcall : call ≤ 1) (k : Fin n) :
    tr (5 * j + 2 * call + 1) i k =
      some (fwdMsg ((baSetup mode G t vk b F session κ).init i)
        (cctx (baSetup mode G t vk b F session κ) 2 j call)
        (callBit mm (baSetup mode G t vk b F session κ) tr i j call)
        (row tr i (5 * j + 2 * call))) := by
  set s := baSetup mode G t vk b F session κ with hs
  have hst : s.t = t := rfl
  have hI_t : (s.init i).t = t := rfl
  have hI_n : (s.init i).n = n := rfl
  have hI_own : (s.init i).ownKey = vk i := rfl
  rw [honest_send_eq mm mode G vk b F session κ tr hrun i hi]
  have hlen := length_viewAt tr i (5 * j + 2 * call + 1)
  rw [piBA_send_lt mm _ _ (by rw [hlen, hI_t]; omega), hlen]
  have hdiv : (5 * j + 2 * call + 1) / 5 = j := by omega
  have hmod : (5 * j + 2 * call + 1) % 5 = 2 * call + 1 := by omega
  rw [hdiv, hmod, if_pos (by omega)]
  rw [baBit_viewAt mm s tr i j (5 * j + 2 * call + 1) (by omega) (by omega)]
  have hrow := viewAt_getD tr i (5 * j + 2 * call + 1) (5 * j + 2 * call) (by omega)
  have hk : k.val < (s.init i).n := by rw [hI_n]; exact k.isLt
  obtain rfl | rfl : call = 0 ∨ call = 1 := by omega
  · simp only [Gen.gbaSend, mul_zero, add_zero, zero_add, if_pos (show (1:ℕ) < 2 by omega)] at hrow ⊢
    rw [callCtx_init]
    exact (eval_confirmSend_one _ _ (noSig_cctx _ _ _ _) _ _ _ _ hk).trans (by rw [hrow]; rfl)
  · simp only [Gen.gbaSend, mul_one, if_neg (show ¬ (3:ℕ) < 2 by omega),
      if_pos (show (3:ℕ) < 4 by omega), show (3:ℕ) - 2 = 1 by rfl,
      show 5 * j + 2 + 1 = 5 * j + 3 by rfl] at hrow ⊢
    rw [callCtx_init, gbaFirst_viewAt mm s tr i j (5 * j + 3) _ (by omega) hj]
    exact (eval_confirmSend_one _ _ (noSig_cctx _ _ _ _) _ _ _ _ hk).trans (by rw [hrow]; rfl)

theorem send_king (mm : Finset (ℕ × ℕ) → ℕ) {n t : ℕ} (mode : Knowledge) (G : AuthGraph n)
    (vk : Fin n → ℕ) (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun (Gen.PiBA mm) (baSetup mode G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (j : ℕ) (hj : j ≤ t) (hij : i.val = j) (k : Fin n) :
    tr (5 * j + 4) i k =
      some (.num (bitNum (gba mm (baSetup mode G t vk b F session κ) tr i j).1)) := by
  set s := baSetup mode G t vk b F session κ with hs
  have hst : s.t = t := rfl
  have hI_t : (s.init i).t = t := rfl
  have hI_n : (s.init i).n = n := rfl
  have hI_self : (s.init i).self = i.val := rfl
  rw [honest_send_eq mm mode G vk b F session κ tr hrun i hi]
  have hlen := length_viewAt tr i (5 * j + 4)
  rw [piBA_send_lt mm _ _ (by rw [hlen, hI_t]; omega), hlen]
  have hdiv : (5 * j + 4) / 5 = j := by omega
  have hmod : (5 * j + 4) % 5 = 4 := by omega
  rw [hdiv, hmod, if_neg (by omega), if_pos (by rw [hI_self, hij]),
    baBit_viewAt mm s tr i j _ (by omega) (by omega), hI_n, getD_replicate_some _ _ _ k.isLt,
    Option.map_some, gbaResult_viewAt mm s tr i j _ _ (le_refl _) hj]
  rfl

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

def SNoSig : Msg → Prop
  | .num _ => True
  | .key _ => True
  | .sig _ _ => False
  | .nil => True
  | .cons a b => SNoSig a ∧ SNoSig b

theorem SNoSig_listMsg (l : List Msg) (h : ∀ x ∈ l, SNoSig x) : SNoSig (listMsg l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a (by simp), ih fun x hx => h x (by simp [hx])⟩

theorem SNoSig_graphMsg (g : Option (List (ℕ × ℕ))) : SNoSig (graphMsg g) := by
  cases g with
  | none => trivial
  | some es =>
    refine ⟨trivial, SNoSig_listMsg _ ?_⟩
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact ⟨trivial, trivial⟩

theorem SNoSig_callCtx (I : LocalInit) (proto phase call : ℕ) :
    SNoSig (callCtx I proto phase call) := by
  unfold callCtx
  apply SNoSig_listMsg
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · split <;> simp [SNoSig]
  · trivial
  · trivial
  · exact SNoSig_graphMsg _

theorem SNoSig_payload (ctx : Msg) (hctx : SNoSig ctx) (x k : ℕ) (b : Bool) :
    SNoSig (payload ctx x k b) := by
  unfold payload
  apply SNoSig_listMsg
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> first | exact hctx | trivial

theorem signs_eval_ofPlain (own : ℕ) (v : View) (m : Msg) (h : SNoSig m) :
    Expr.eval own v (Expr.ofPlain m) = m := by
  induction m with
  | num => rfl
  | key => rfl
  | sig => exact absurd h id
  | nil => rfl
  | cons a b iha ihb =>
    simp only [Expr.ofPlain, Expr.eval]
    rw [iha h.1, ihb h.2]

theorem SubExpr.signOwn_num {a : Expr} {x : ℕ} : ¬ SubExpr (.signOwn a) (.num x) := by
  intro h; cases h

theorem SubExpr.signOwn_key {a : Expr} {x : ℕ} : ¬ SubExpr (.signOwn a) (.key x) := by
  intro h; cases h

theorem SubExpr.signOwn_nil {a : Expr} : ¬ SubExpr (.signOwn a) .nil := by
  intro h; cases h

theorem SubExpr.signOwn_recv {a : Expr} {r i : ℕ} : ¬ SubExpr (.signOwn a) (.recv r i) := by
  intro h; cases h

theorem SubExpr.cons_inv {x a b : Expr} (h : SubExpr x (.cons a b)) :
    x = .cons a b ∨ SubExpr x a ∨ SubExpr x b := by
  cases h with
  | refl => exact Or.inl rfl
  | consL h => exact Or.inr (Or.inl h)
  | consR h => exact Or.inr (Or.inr h)

theorem subExpr_ofPlain (a : Expr) (m : Msg) : ¬ SubExpr (.signOwn a) (Expr.ofPlain m) := by
  induction m with
  | num => exact SubExpr.signOwn_num
  | key => exact SubExpr.signOwn_key
  | sig => exact SubExpr.signOwn_nil
  | nil => exact SubExpr.signOwn_nil
  | cons x y ihx ihy =>
    intro h
    rcases SubExpr.cons_inv h with h' | h' | h'
    · cases h'
    · exact ihx h'
    · exact ihy h'

theorem subExpr_listExpr {a : Expr} {l : List Expr} (h : SubExpr (.signOwn a) (listExpr l)) :
    ∃ e ∈ l, SubExpr (.signOwn a) e := by
  induction l with
  | nil => exact absurd h SubExpr.signOwn_nil
  | cons x l ih =>
    rcases SubExpr.cons_inv h with h' | h' | h'
    · cases h'
    · exact ⟨x, by simp, h'⟩
    · obtain ⟨e, he, h''⟩ := ih h'
      exact ⟨e, by simp [he], h''⟩

theorem subExpr_directExpr {a : Expr} {ctx : Msg} {x k : ℕ} {b : Bool}
    (h : SubExpr (.signOwn a) (directExpr ctx x k b)) :
    a = Expr.ofPlain (payload ctx x k b) := by
  obtain ⟨e, he, h'⟩ := subExpr_listExpr h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact absurd h' SubExpr.signOwn_num
  · exact absurd h' SubExpr.signOwn_key
  · exact absurd h' SubExpr.signOwn_num
  · cases h' with
    | refl => rfl
    | signOwn h'' => exact absurd h'' (subExpr_ofPlain _ _)

theorem replicate_getD {α : Type} {n k : ℕ} {D e : α}
    (h : (List.replicate n (some D)).getD k none = some e) : e = D := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
  split at h
  · simpa using h.symm
  · simp at h

theorem sig_of_confirmSend {I : LocalInit} {ctx : Msg} {b : Bool} {v : View} {r0 st k : ℕ}
    {e a : Expr} (he : (confirmSend I ctx b v r0 st).getD k none = some e)
    (ha : SubExpr (.signOwn a) e) : a = Expr.ofPlain (payload ctx I.self I.ownKey b) := by
  unfold confirmSend at he
  split_ifs at he
  · have := replicate_getD he
    subst this
    exact subExpr_directExpr ha
  · have := replicate_getD he
    subst this
    rcases SubExpr.cons_inv ha with h' | h' | h'
    · cases h'
    · obtain ⟨y, hy, h''⟩ := subExpr_listExpr h'
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨x, -, rfl⟩ := hy
      split_ifs at h'' with h1 h2
      · subst h1; exact subExpr_directExpr h''
      · exact absurd h'' SubExpr.signOwn_recv
      · exact absurd h'' SubExpr.signOwn_nil
    · obtain ⟨y, hy, h''⟩ := subExpr_listExpr h'
      simp only [List.mem_map] at hy
      obtain ⟨x, -, rfl⟩ := hy
      rcases SubExpr.cons_inv h'' with h3 | h3 | h3
      · cases h3
      · exact absurd h3 SubExpr.signOwn_num
      · exact absurd h3 SubExpr.signOwn_key

theorem ownSigned_piBA (mm : Finset (ℕ × ℕ) → ℕ) {n t : ℕ} (mode : Knowledge) (G : AuthGraph n)
    (vk : Fin n → ℕ) (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (h : Fin n) (r : ℕ) (w : Msg)
    (hw : OwnSigned (Gen.PiBA mm) (baSetup mode G t vk b F session κ) tr h r w) :
    ∃ j call : ℕ, j ≤ t ∧ call ≤ 1 ∧ (r = 5 * j + 2 * call ∨ r = 5 * j + 2 * call + 1) ∧
      w = payload (cctx (baSetup mode G t vk b F session κ) 2 j call) h.val (vk h)
        (callBit mm (baSetup mode G t vk b F session κ) tr h j call) := by
  obtain ⟨k, e, he, a, ha, hev⟩ := hw
  set s := baSetup mode G t vk b F session κ with hs
  have hlen : (viewAt tr h r).length = r := length_viewAt tr h r
  have hIt : (s.init h).t = t := rfl
  have hself : (s.init h).self = h.val := rfl
  have hown : (s.init h).ownKey = vk h := rfl
  have hst : s.t = t := rfl
  have hvk : s.vk h = vk h := rfl
  simp only [Gen.PiBA, hlen, hIt] at he
  have hdm := Nat.div_add_mod r 5
  by_cases hr : r < 5 * (t + 1)
  · rw [if_pos hr] at he
    have hj : r / 5 ≤ t := by omega
    have hmod := Nat.mod_lt r (show 5 > 0 by norm_num)
    split_ifs at he with hs4 hking
    · unfold Gen.gbaSend at he
      split_ifs at he with hs2
      ·
        have ha' := sig_of_confirmSend he ha
        refine ⟨r / 5, 0, hj, by norm_num, by omega, ?_⟩
        rw [← hev, ha', signs_eval_ofPlain _ _ _ (SNoSig_payload _ (SNoSig_callCtx _ _ _ _) _ _ _),
          callCtx_init, hself, hown]
        congr 1
        simp only [callBit]
        exact baBit_viewAt mm s tr h (r / 5) r (by omega) (by omega)
      ·
        have ha' := sig_of_confirmSend he ha
        refine ⟨r / 5, 1, hj, le_rfl, by omega, ?_⟩
        rw [← hev, ha', signs_eval_ofPlain _ _ _ (SNoSig_payload _ (SNoSig_callCtx _ _ _ _) _ _ _),
          callCtx_init, hself, hown]
        congr 1
        simp only [callBit, if_neg (show (1 : ℕ) ≠ 0 by norm_num)]
        rw [baBit_viewAt mm s tr h (r / 5) r (by omega) (by omega)]
        rw [gbaFirst_viewAt mm s tr h (r / 5) r _ (by omega) (by omega)]
    · have := replicate_getD he
      subst this
      exact absurd ha SubExpr.signOwn_num
    · simp at he
  · rw [if_neg hr] at he
    simp at he

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

theorem bitNum_injective : Function.Injective bitNum := by
  intro a b h; cases a <;> cases b <;> simp_all [bitNum]

theorem callOK_phase (mm : Finset (ℕ × ℕ) → ℕ) {n t : ℕ} (mode : Knowledge) (G : AuthGraph n)
    (vk : Fin n → ℕ) (hvk : Function.Injective vk) (b : Fin n → Bool) (F : Finset (Fin n))
    (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun (Gen.PiBA mm) (baSetup mode G t vk b F session κ) tr)
    (j call : ℕ) (hj : j ≤ t) (hcall : call ≤ 1) :
    CallOK (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) 2 j call) (5 * j + 2 * call)
      (fun h => callBit mm (baSetup mode G t vk b F session κ) tr h j call) := by
  refine ⟨fun i hi k => send_direct mm mode G vk b F session κ tr hrun i hi j call hj hcall k,
    fun i hi k => send_fwd mm mode G vk b F session κ tr hrun i hi j call hj hcall k, ?_⟩
  intro x hx p hp i r m _ hm b' hsub
  obtain ⟨r', -, hown⟩ := sig_provenance (Gen.PiBA mm) (baSetup mode G t vk b F session κ) hvk tr
    hrun x hx r i p (Or.inr hp) m hm _ hsub
  obtain ⟨j', call', -, -, -, heq⟩ := ownSigned_piBA mm mode G vk b F session κ tr x r' _ hown
  simp only [payload, listMsg, cctx, List.foldr, Msg.cons.injEq, Msg.num.injEq, true_and,
    and_true] at heq
  obtain ⟨⟨hjj, hcc⟩, hb⟩ := heq
  subst hjj; subst hcc
  exact bitNum_injective hb.2

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

theorem parseAux_len_flat (l : List Bool) : (l.flatMap fun d => [true, d]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

theorem parseAux_encNat_len (k : ℕ) : (encNat k).length = 2 * k.size + 1 := by
  simp [encNat, Nat.size_eq_bits_len]; ring

theorem parseAux_encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [parseAux_encNat_len, parseAux_encNat_len]; have := Nat.size_le_size h; omega

theorem parseAux_encNat_small {a : ℕ} (h : a ≤ 2) : (encNat a).length ≤ 5 := by
  have := parseAux_encNat_mono h; rw [show (encNat 2).length = 5 by decide] at this; exact this

theorem parseAux_bitNum_le (b : Bool) : bitNum b ≤ 1 := by cases b <;> simp [bitNum]

theorem parseAux_listMsg_len (l : List Msg) :
    (encMsg (listMsg l)).length = 3 * l.length + 3 + (l.map fun m => (encMsg m).length).sum := by
  induction l with
  | nil => simp [listMsg, encMsg]
  | cons a l ih =>
    simp only [listMsg, List.foldr_cons] at ih ⊢
    simp [encMsg, ih]; ring

theorem parseAux_toList_listMsg (l : List Msg) : Msg.toList? (listMsg l) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listMsg, List.foldr_cons] at ih ⊢; simp [Msg.toList?, ih]

variable {n : ℕ}

theorem parseAux_directLimit_init (s : Setup n) (p q : Fin n) :
    directLimit (s.init p) = directLimit (s.init q) := rfl

theorem parseAux_graph_init (s : Setup n) (p : Fin n) :
    (s.init p).graph = (match s.mode with
      | .publicGraph => some s.edgeList
      | .localTables => none) := rfl

theorem parseAux_direct_size (s : Setup n) (henc : s.EncodingOK) (proto phase call : ℕ)
    (hproto : proto ≤ 2) (hphase : phase ≤ s.t) (hcall : call ≤ 1)
    (hsend : s.sender = none) (x : Fin n) (k : ℕ) (hk : (encNat k).length ≤ s.κ) (bit : Bool) (p : Fin n) :
    (encMsg (directMsg (cctx s proto phase call) x.val k bit)).length ≤ directLimit (s.init p) := by
  obtain ⟨h1, hn, ht, hs, -⟩ := henc
  have hx : (encNat x.val).length ≤ s.κ := le_trans (parseAux_encNat_mono x.isLt.le) hn
  have hph : (encNat phase).length ≤ s.κ := le_trans (parseAux_encNat_mono hphase) ht
  have hpr := parseAux_encNat_small hproto
  have hca := parseAux_encNat_small (le_trans hcall (by norm_num))
  have hb := parseAux_encNat_small (le_trans (parseAux_bitNum_le bit) (by norm_num : 1 ≤ 2))
  have h0 : (encNat 0).length = 1 := by decide
  have hκ : (s.init p).κ = s.κ := rfl
  simp only [directLimit, parseAux_graph_init, directMsg, payload, cctx, hsend, hκ]
  cases s.mode <;> simp [encMsg, parseAux_listMsg_len] <;> omega

theorem parseAux_parseRaw_direct (ctx : Msg) (x k : ℕ) (b : Bool) :
    parseDirectRaw ctx x (directMsg ctx x k b) = some (k, b) := by
  cases b <;> simp [directMsg, listMsg, parseDirectRaw, bitNum, verify]

theorem parseAux_parseDirect_nil (L : ℕ) (ctx : Msg) (x : ℕ) : parseDirect L ctx x .nil = none := by
  unfold parseDirect; split <;> rfl

theorem parseAux_parseDirect_size {L : ℕ} {ctx m : Msg} {x : ℕ} {r : ℕ × Bool}
    (h : parseDirect L ctx x m = some r) : (encMsg m).length ≤ L := by
  unfold parseDirect at h; split at h
  · assumption
  · simp at h

theorem parseAux_sum_le {α : Type} (l : List α) (f : α → ℕ) (D : ℕ) (h : ∀ a ∈ l, f a ≤ D) :
    (l.map f).sum ≤ l.length * D := by
  have := List.sum_le_card_nsmul (l.map f) D (by simpa using h)
  simpa using this

theorem parseAux_mem_table (s : Setup n) (i : Fin n) (e : ℕ × ℕ) (he : e ∈ s.table i) :
    ∃ x : Fin n, s.G.adj x i = true ∧ e = (x.val, s.vk x) := by
  simp only [Setup.table, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨x, hx⟩ := he
  by_cases hadj : s.G.adj x i = true
  · rw [if_pos hadj] at hx; exact ⟨x, hadj, (Option.some.inj hx).symm⟩
  · rw [if_neg hadj] at hx; simp at hx

theorem parseAux_table_fst (s : Setup n) (i : Fin n) :
    (s.table i).map Prod.fst =
      ((List.finRange n).filter fun x => s.G.adj x i).map Fin.val := by
  simp only [Setup.table]
  induction (List.finRange n) with
  | nil => rfl
  | cons a l ih =>
    by_cases h : s.G.adj a i = true
    · simp [List.filterMap_cons, List.filter_cons, h, ih]
    · simp [List.filterMap_cons, List.filter_cons, h, ih]

theorem parseAux_table_nodup (s : Setup n) (i : Fin n) : ((s.table i).map Prod.fst).Nodup := by
  rw [parseAux_table_fst]
  exact (List.Nodup.filter _ (List.nodup_finRange n)).map Fin.val_injective

theorem parseAux_table_len (s : Setup n) (i : Fin n) : (s.table i).length ≤ n := by
  simp only [Setup.table]
  exact le_trans (List.length_filterMap_le _ _) (by simp)

theorem parse_direct (n t : ℕ) (mode : Knowledge) (G : AuthGraph n) (vk : Fin n → ℕ)
    (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ)
    (henc : (baSetup mode G t vk b F session κ).EncodingOK)
    (proto phase call : ℕ) (hproto : proto ≤ 2) (hphase : phase ≤ t) (hcall : call ≤ 1)
    (p x : Fin n) (bit : Bool) :
    parseDirect (directLimit ((baSetup mode G t vk b F session κ).init p))
        (cctx (baSetup mode G t vk b F session κ) proto phase call) x.val
        (directMsg (cctx (baSetup mode G t vk b F session κ) proto phase call) x.val (vk x) bit) =
      some (vk x, bit) := by
  unfold parseDirect
  rw [if_pos (parseAux_direct_size _ henc proto phase call hproto hphase hcall rfl x (vk x)
    (henc.2.2.2.2 x) bit p)]
  exact parseAux_parseRaw_direct _ _ _ _

theorem parse_fwd (n t : ℕ) (mode : Knowledge) (G : AuthGraph n) (vk : Fin n → ℕ)
    (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ)
    (henc : (baSetup mode G t vk b F session κ).EncodingOK)
    (proto phase call : ℕ) (hproto : proto ≤ 2) (hphase : phase ≤ t) (hcall : call ≤ 1)
    (p i : Fin n) (bit : Bool) (rcv0 : List (Option Msg)) :
    parseForward ((baSetup mode G t vk b F session κ).init p)
        (cctx (baSetup mode G t vk b F session κ) proto phase call) i.val
        (fwdMsg ((baSetup mode G t vk b F session κ).init i)
          (cctx (baSetup mode G t vk b F session κ) proto phase call) bit rcv0) =
      some ((List.range n).map (directRec ((baSetup mode G t vk b F session κ).init i)
          (cctx (baSetup mode G t vk b F session κ) proto phase call) bit rcv0),
        (baSetup mode G t vk b F session κ).table i) := by
  set s := baSetup mode G t vk b F session κ with hs
  set ctx := cctx s proto phase call with hctx
  set D := directLimit (s.init p) with hD
  have hDi : directLimit (s.init i) = D := rfl
  have hself : (s.init i).self = i.val := rfl
  have hown : (s.init i).ownKey = vk i := rfl
  have hn : (s.init p).n = n := rfl
  have hni : (s.init i).n = n := rfl
  have htab : (s.init i).table = s.table i := rfl
  have hκp : (s.init p).κ = κ := rfl
  have hκ1 : 1 ≤ κ := henc.1

  set g : ℕ → Msg := fun x =>
    if x = i.val then directMsg ctx i.val (vk i) bit
    else if (directRec (s.init i) ctx bit rcv0 x).isSome then (rcv0.getD x none).getD .nil
    else .nil with hg
  have hfwd : fwdMsg (s.init i) ctx bit rcv0 =
      .cons (listMsg ((List.range n).map g))
        (listMsg ((s.table i).map fun e => .cons (.num e.1) (.key e.2))) := by
    simp only [fwdMsg, hself, hown, hni, htab, hg]
  have hgparse : ∀ x ∈ List.range n,
      parseDirect D ctx x (g x) = directRec (s.init i) ctx bit rcv0 x := by
    intro x hx
    by_cases hxi : x = i.val
    · subst hxi
      have := parse_direct n t mode G vk b F session κ henc proto phase call hproto hphase hcall
        p i bit
      simp only [hg, if_pos rfl]
      rw [this]
      simp [directRec, hself, hown]
    · have hxs : x ≠ (s.init i).self := by rw [hself]; exact hxi
      simp only [hg, if_neg hxi, directRec, if_neg hxs]
      cases hr : rcv0.getD x none with
      | none => simp [parseAux_parseDirect_nil]
      | some m =>
        cases hp : parseDirect (directLimit (s.init i)) ctx x m with
        | none => simp [hp, parseAux_parseDirect_nil]
        | some r => simp only [hp, Option.isSome_some, if_true, Option.getD_some]; exact hp
  have hgsize : ∀ x ∈ List.range n, (encMsg (g x)).length ≤ D := by
    intro x hx
    have h256 : 3 ≤ D := by simp only [hD, directLimit]; omega
    by_cases hxi : x = i.val
    · simp only [hg, if_pos hxi]
      exact parseAux_direct_size _ henc proto phase call hproto hphase hcall rfl i (vk i)
        (henc.2.2.2.2 i) bit p
    · simp only [hg, if_neg hxi]
      have hxs : x ≠ (s.init i).self := by rw [hself]; exact hxi
      split_ifs with hsome
      · simp only [directRec, if_neg hxs] at hsome
        cases hr : rcv0.getD x none with
        | none => rw [hr] at hsome; simp at hsome
        | some m =>
          rw [hr] at hsome
          obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 hsome
          simpa [hDi] using parseAux_parseDirect_size hr'
      · simpa [encMsg] using h256
  have htsize : ∀ e ∈ s.table i,
      (encMsg (Msg.cons (.num e.1) (.key e.2))).length ≤ 9 + 2 * κ := by
    intro e he
    obtain ⟨x, -, rfl⟩ := parseAux_mem_table s i e he
    have h1 : (encNat x.val).length ≤ κ := le_trans (parseAux_encNat_mono x.isLt.le) henc.2.1
    have h2 : (encNat (vk x)).length ≤ κ := henc.2.2.2.2 x
    have h3 : (encNat (s.vk x)).length ≤ κ := henc.2.2.2.2 x
    simp [encMsg]; omega
  have hsize : (encMsg (fwdMsg (s.init i) ctx bit rcv0)).length ≤ forwardLimit (s.init p) := by
    rw [hfwd]
    simp only [encMsg, List.length_append, parseAux_listMsg_len, List.map_map]
    have hV := parseAux_sum_le _ (fun x => (encMsg (g x)).length) D hgsize
    have hT := parseAux_sum_le _ ((fun m => (encMsg m).length) ∘ fun e : ℕ × ℕ =>
      Msg.cons (.num e.1) (.key e.2)) (9 + 2 * κ) (fun e he => htsize e he)
    have hL := parseAux_table_len s i
    have hD256 : 256 ≤ D := by simp only [hD, directLimit]; omega
    simp only [List.length_map, List.length_range] at hV hT ⊢
    have hLm : (s.table i).length * (9 + 2 * κ) ≤ n * (9 + 2 * κ) := Nat.mul_le_mul_right _ hL
    simp only [forwardLimit, hn, hκp, ← hD]
    simp only [Function.comp_def, List.length_cons, List.length_nil] at hT hV ⊢
    nlinarith
  unfold parseForward
  rw [if_pos hsize, hfwd, hn]
  simp only [parseForwardRaw, parseAux_toList_listMsg, List.map_map]
  have hes : (s.table i).map (parseEntry ∘ fun e : ℕ × ℕ => Msg.cons (.num e.1) (.key e.2)) =
      (s.table i).map some := by
    apply List.map_congr_left; intro e _; rfl
  have htbl : ((s.table i).map some).filterMap id = s.table i := by simp
  rw [hes, htbl]
  have hall : ((s.table i).map some).all Option.isSome = true := by simp
  have hall2 : (s.table i).all (fun e => decide (e.1 < n ∧ e.1 ≠ i.val)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro e he
    obtain ⟨x, hadj, rfl⟩ := parseAux_mem_table s i e he
    refine ⟨x.isLt, fun h => ?_⟩
    have : x = i := Fin.ext h
    subst this
    have := s.G.loopless x
    simp_all
  rw [if_pos ⟨by simp, hall, hall2, parseAux_table_nodup s i⟩]
  congr 2
  apply List.map_congr_left
  intro x hx
  have hxn : x < n := List.mem_range.1 hx
  rw [← hgparse x hx]
  congr 1
  simp [List.getD_eq_getElem?_getD, hxn]

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA

theorem konig_nat (E : Finset (ℕ × ℕ)) (X Y : Finset ℕ) (hXY : Disjoint X Y)
    (hE : ∀ e ∈ E, (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)) :
    ∃ K : Finset ℕ, (∀ e ∈ E, e.1 ∈ K ∨ e.2 ∈ K) ∧
      ∃ M ⊆ E, IsMatchingSet M ∧ M.card = K.card := by
  classical
  set N : ℕ → Finset ℕ := fun x =>
    (E.filter (fun e => e.1 = x)).image Prod.snd ∪ (E.filter (fun e => e.2 = x)).image Prod.fst
    with hNdef
  have hN : ∀ x y, y ∈ N x ↔ (x, y) ∈ E ∨ (y, x) ∈ E := by
    intro x y
    simp only [hNdef, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨e, ⟨he, rfl⟩, rfl⟩ | ⟨e, ⟨he, rfl⟩, rfl⟩)
      · left; simpa using he
      · right; simpa using he
    · rintro (h | h)
      · exact Or.inl ⟨(x, y), ⟨h, rfl⟩, rfl⟩
      · exact Or.inr ⟨(y, x), ⟨h, rfl⟩, rfl⟩
  have hXnY : ∀ x, x ∈ X → x ∉ Y := fun x hx hy => Finset.disjoint_left.1 hXY hx hy
  have hNY : ∀ x ∈ X, ∀ y ∈ N x, y ∈ Y := by
    intro x hx y hy
    rcases (hN x y).1 hy with h | h
    · rcases hE _ h with h' | h'
      · exact h'.2
      · exact absurd h'.1 (hXnY x hx)
    · rcases hE _ h with h' | h'
      · exact absurd h'.2 (hXnY x hx)
      · exact h'.1
  set df : Finset ℕ → ℤ := fun s => (s.card : ℤ) - (s.biUnion N).card with hdf
  obtain ⟨S, hSmem, hSmax⟩ := X.powerset.exists_max_image df ⟨∅, by simp⟩
  have hSX : S ⊆ X := Finset.mem_powerset.1 hSmem
  set d := df S with hd
  have hd0 : 0 ≤ d := by
    have := hSmax ∅ (by simp)
    simpa [hdf] using this

  let t : {x // x ∈ X} → Finset (ℕ ⊕ Fin d.toNat) := fun x =>
    (N x.1).map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr
  have hall : ∀ s : Finset {x // x ∈ X}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨x0, hx0⟩ := hs
    have hsub : ((s.image Subtype.val).biUnion N).map Function.Embedding.inl ∪
        Finset.univ.map Function.Embedding.inr ⊆ s.biUnion t := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_biUnion, t, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
      rcases hz with ⟨y, ⟨x, ⟨x', hx', rfl⟩, hy⟩, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨x', hx', Or.inl ⟨y, hy, rfl⟩⟩
      · exact ⟨x0, hx0, Or.inr ⟨i, rfl⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_map] at hz1 hz2
      obtain ⟨a, -, rfl⟩ := hz1
      obtain ⟨b, -, hb⟩ := hz2
      cases hb), Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
    have hm := hSmax (s.image Subtype.val) (Finset.mem_powerset.2 (by
      intro x hx; simp only [Finset.mem_image] at hx; obtain ⟨x', -, rfl⟩ := hx; exact x'.2))
    simp only [hdf] at hm
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hm
    have : (s.card : ℤ) ≤ ((s.image Subtype.val).biUnion N).card + d.toNat := by
      rw [Int.toNat_of_nonneg hd0]; simp only [hd, hdf]; linarith
    have hc' : (((s.image Subtype.val).biUnion N).card : ℤ) + d.toNat ≤ (s.biUnion t).card := by
      exact_mod_cast hc
    exact_mod_cast this.trans hc'
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall

  let yo : {x // x ∈ X} → ℕ := fun x => Sum.elim id (fun _ => 0) (f x)
  let R := (Finset.univ : Finset {x // x ∈ X}).filter (fun x => (f x).isLeft = true)
  let D := (Finset.univ : Finset {x // x ∈ X}).filter (fun x => ¬ (f x).isLeft = true)
  have hRD : R.card + D.card = X.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
  have hD : D.card ≤ d.toNat := by
    have hsub : D.image f ⊆ Finset.univ.map Function.Embedding.inr := by
      intro z hz
      simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      cases hfx : f x with
      | inl _ => rw [hfx] at hx; simp at hx
      | inr i => simp
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at this
    exact this
  have hyo : ∀ x ∈ R, f x = Sum.inl (yo x) := by
    intro x hx
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases hfx : f x with
    | inl y => simp [yo, hfx]
    | inr _ => rw [hfx] at hx; simp at hx
  have hyoN : ∀ x ∈ R, yo x ∈ N x.1 := by
    intro x hx
    have h1 := hft x
    rw [hyo x hx] at h1
    simp only [t, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨y, hy, hy'⟩ | ⟨i, hi⟩
    · simp only [Function.Embedding.inl_apply, Sum.inl.injEq] at hy'; rw [← hy']; exact hy
    · simp at hi
  have hyoY : ∀ x ∈ R, yo x ∈ Y := fun x hx => hNY x.1 x.2 _ (hyoN x hx)
  let ori : ℕ → ℕ → ℕ × ℕ := fun x y => if (x, y) ∈ E then (x, y) else (y, x)
  have hori : ∀ x ∈ R, ori x.1 (yo x) ∈ E := by
    intro x hx
    simp only [ori]
    split_ifs with h
    · exact h
    · exact ((hN _ _).1 (hyoN x hx)).resolve_left h
  have hends : ∀ x : {x // x ∈ X}, ∀ y : ℕ,
      ((ori x.1 y).1 = x.1 ∧ (ori x.1 y).2 = y) ∨ ((ori x.1 y).1 = y ∧ (ori x.1 y).2 = x.1) := by
    intro x y; simp only [ori]; split_ifs <;> simp
  let M := R.image (fun x => ori x.1 (yo x))

  have hdisj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ u, (u = a.1 ∨ u = yo a) → ∀ v, (v = b.1 ∨ v = yo b) →
      u ≠ v := by
    intro a ha b hb hab u hu v hv huv
    subst huv
    rcases hu with rfl | rfl <;> rcases hv with h | h
    · exact hab (Subtype.ext h)
    · exact hXnY _ a.2 (h ▸ hyoY b hb)
    · exact hXnY _ b.2 (h ▸ hyoY a ha)
    · apply hab; apply hfinj; rw [hyo a ha, hyo b hb, h]
  have hinj : Set.InjOn (fun x : {x // x ∈ X} => ori x.1 (yo x)) R := by
    intro a ha b hb hab
    by_contra hne
    have key := hdisj a ha b hb hne
    rcases hends a (yo a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hends b (yo b) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact key _ (Or.inl rfl) _ (Or.inl rfl) (by
        have := congrArg Prod.fst hab; simp only at this; rw [h1, h3] at this; exact this)
    · exact key _ (Or.inl rfl) _ (Or.inr rfl) (by
        have := congrArg Prod.fst hab; simp only at this; rw [h1, h3] at this; exact this)
    · exact key _ (Or.inr rfl) _ (Or.inl rfl) (by
        have := congrArg Prod.fst hab; simp only at this; rw [h1, h3] at this; exact this)
    · exact key _ (Or.inr rfl) _ (Or.inr rfl) (by
        have := congrArg Prod.fst hab; simp only at this; rw [h1, h3] at this; exact this)
  have hMmatch : IsMatchingSet M := by
    intro e he e' he' hne
    simp only [M, Finset.mem_image] at he he'
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨b, hb, rfl⟩ := he'
    have hab : a ≠ b := fun h => hne (by rw [h])
    have key := hdisj a ha b hb hab
    have e1 : ∀ w, (w = (ori a.1 (yo a)).1 ∨ w = (ori a.1 (yo a)).2) → (w = a.1 ∨ w = yo a) := by
      intro w hw
      rcases hends a (yo a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl <;> simp [h1, h2]
    have e2 : ∀ w, (w = (ori b.1 (yo b)).1 ∨ w = (ori b.1 (yo b)).2) → (w = b.1 ∨ w = yo b) := by
      intro w hw
      rcases hends b (yo b) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl <;> simp [h1, h2]
    exact ⟨key _ (e1 _ (Or.inl rfl)) _ (e2 _ (Or.inl rfl)),
      key _ (e1 _ (Or.inl rfl)) _ (e2 _ (Or.inr rfl)),
      key _ (e1 _ (Or.inr rfl)) _ (e2 _ (Or.inl rfl)),
      key _ (e1 _ (Or.inr rfl)) _ (e2 _ (Or.inr rfl))⟩
  have hMsub : M ⊆ E := by
    intro e he
    simp only [M, Finset.mem_image] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact hori a ha
  have hMcard : M.card = R.card := Finset.card_image_of_injOn hinj

  set K := (X \ S) ∪ S.biUnion N with hK
  have hKcard : (K.card : ℤ) = X.card - d := by
    rw [hK, Finset.card_union_of_disjoint]
    · rw [Finset.card_sdiff_of_subset hSX]
      simp only [hd, hdf]
      have := Finset.card_le_card hSX
      push_cast [this]; ring
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_sdiff] at hz1
      simp only [Finset.mem_biUnion] at hz2
      obtain ⟨x, hx, hzx⟩ := hz2
      exact hXnY z hz1.1 (hNY x (hSX hx) z hzx)
  have hKcov : ∀ e ∈ E, e.1 ∈ K ∨ e.2 ∈ K := by
    intro e he
    simp only [hK, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    rcases hE e he with ⟨h1, _⟩ | ⟨_, h2⟩
    · by_cases hs : e.1 ∈ S
      · exact Or.inr (Or.inr ⟨e.1, hs, (hN _ _).2 (Or.inl he)⟩)
      · exact Or.inl (Or.inl ⟨h1, hs⟩)
    · by_cases hs : e.2 ∈ S
      · exact Or.inl (Or.inr ⟨e.2, hs, (hN _ _).2 (Or.inr he)⟩)
      · exact Or.inr (Or.inl ⟨h2, hs⟩)
  have hle : K.card ≤ M.card := by
    have h1 : (K.card : ℤ) ≤ M.card := by
      rw [hKcard, hMcard]
      have : (D.card : ℤ) ≤ d := by
        have := hD; rw [← Int.toNat_of_nonneg hd0]; exact_mod_cast this
      have h2 : (R.card : ℤ) + D.card = X.card := by exact_mod_cast hRD
      linarith
    exact_mod_cast h1
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hle
  refine ⟨K, hKcov, M', hM'sub.trans hMsub, ?_, hM'card⟩
  intro e he e' he' hne
  exact hMmatch e (hM'sub he) e' (hM'sub he') hne

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

theorem s5_row_getD {n : ℕ} (tr : Trace n) (p : Fin n) (r : ℕ) (i : Fin n) :
    (row tr p r).getD i.val none = tr r i p := by
  simp [row, List.getD_eq_getElem?_getD]

theorem s5_parseDirect_sub {L : ℕ} {ctx : Msg} {x : ℕ} {w : Msg} {k : ℕ} {bb : Bool}
    (h : parseDirect L ctx x w = some (k, bb)) : Sub (.sig k (payload ctx x k bb)) w := by
  simp only [parseDirect] at h
  split_ifs at h with hl
  unfold parseDirectRaw at h
  split at h
  · rename_i x' k' bnum σ
    split_ifs at h with hc
    obtain ⟨-, -, hv⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [verify, decide_eq_true_eq] at hv
    subst hv
    exact Sub.consR (Sub.consR (Sub.consR (Sub.consL (Sub.refl _))))
  · simp at h

theorem s5_toList_sub : ∀ {v : Msg} {vs : List Msg}, Msg.toList? v = some vs → ∀ y ∈ vs, Sub y v
  | .nil, vs, h, y, hy => by simp [Msg.toList?] at h; subst h; simp at hy
  | .cons a b, vs, h, y, hy => by
      simp only [Msg.toList?, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Sub.consL (Sub.refl _)
      · exact Sub.consR (s5_toList_sub hl y hy)
  | .num _, vs, h, _, _ => by simp [Msg.toList?] at h
  | .key _, vs, h, _, _ => by simp [Msg.toList?] at h
  | .sig _ _, vs, h, _, _ => by simp [Msg.toList?] at h

theorem s5_parseForward_rec {I : LocalInit} {ctx : Msg} {j : ℕ} {m : Msg}
    {vec : List (Option (ℕ × Bool))} {tab : List (ℕ × ℕ)}
    (h : parseForward I ctx j m = some (vec, tab)) {x k : ℕ} {bb : Bool}
    (hx : vec.getD x none = some (k, bb)) :
    ∃ w, Sub w m ∧ parseDirect (directLimit I) ctx x w = some (k, bb) := by
  simp only [parseForward] at h
  split_ifs at h with hl
  unfold parseForwardRaw at h
  split at h
  · rename_i vecm tabm
    split at h
    · rename_i vs ts hvs hts
      simp only at h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hxn : x < I.n := by
        by_contra hxn
        rw [List.getD_eq_default] at hx
        · simp at hx
        · simp; omega
      rw [List.getD_eq_getElem _ _ (by simpa using hxn)] at hx
      simp only [List.getElem_map, List.getElem_range] at hx
      by_cases hxl : x < vs.length
      · refine ⟨vs.getD x .nil, ?_, hx⟩
        rw [List.getD_eq_getElem _ _ hxl]
        exact Sub.consL (s5_toList_sub hvs _ (List.getElem_mem _))
      · rw [List.getD_eq_default _ _ (by omega)] at hx
        simp [parseDirect, parseDirectRaw] at hx
    · simp at h
  · simp at h

theorem s5_sub_trans : ∀ {a b c : Msg}, Sub a b → Sub b c → Sub a c := by
  intro a b c hab hbc
  induction hbc with
  | refl _ => exact hab
  | consL _ ih => exact Sub.consL (ih hab)
  | consR _ ih => exact Sub.consR (ih hab)
  | sig _ ih => exact Sub.sig (ih hab)

theorem s5_validity (mm : Finset (ℕ × ℕ) → ℕ) (hmm : MatchBound mm) (n t : ℕ)
    (mode : Knowledge) (G : AuthGraph n) (vk : Fin n → ℕ) (hvk : Function.Injective vk)
    (b : Fin n → Bool) (F : Finset (Fin n)) (hF : F.card ≤ t) (session κ : ℕ)
    (henc : (baSetup mode G t vk b F session κ).EncodingOK) (tr : Trace n)
    (proto phase call : ℕ) (hproto : proto ≤ 2) (hphase : phase ≤ t) (hcall : call ≤ 1)
    (r0 : ℕ) (β : Fin n → Bool)
    (hok : CallOK (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β)
    (c : Bool) (hc : ∀ i : Fin n, i ∉ F → β i = c) (p : Fin n) (hp : p ∉ F) :
    confRes mm (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β p = some c := by
  set s := baSetup mode G t vk b F session κ with hs
  set ctx := cctx s proto phase call with hctx
  set I := s.init p with hI
  set rcv0 := row tr p r0 with hrcv0
  set rcv1 := row tr p (r0 + 1) with hrcv1
  have hIn : I.n = n := rfl
  have hIt : I.t = t := rfl
  have hIself : I.self = p.val := rfl
  have hIkey : I.ownKey = vk p := rfl
  have hItab : I.table = s.table p := rfl
  have hsF : s.F = F := rfl
  have hsvk : s.vk = vk := rfl

  have hD : ∀ x : Fin n, x ∉ F → directRec I ctx c rcv0 x.val = some (vk x, c) := by
    intro x hx
    unfold directRec
    by_cases hxp : x.val = I.self
    · have : x = p := Fin.ext (by rw [hxp, hIself])
      subst this
      rw [if_pos hxp, hIkey]
    · rw [if_neg hxp, hrcv0, s5_row_getD, hok.1 x hx p, hc x hx]
      exact parse_direct n t mode G vk b F session κ henc proto phase call hproto hphase hcall p x c

  have hS : ∀ x : Fin n, x ∉ F → x.val ∈ confirmSupp I ctx c rcv0 rcv1 := by
    intro x hx
    simp only [confirmSupp, Finset.mem_filter, Finset.mem_range]
    refine ⟨by rw [hIn]; exact x.isLt, ?_⟩
    rw [hD x hx]
    simp only [decide_true, Bool.true_and, List.all_cons, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hIn])]
      simp only [List.getElem_map, List.getElem_range]
      rw [hD x hx]
      cases c <;> simp
    · intro vec hvec hbad
      simp only [List.mem_filterMap, List.mem_range] at hvec
      obtain ⟨j, hjn, hj⟩ := hvec
      split_ifs at hj with hjs
      split at hj
      · rename_i m hm
        obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.1 hj
        obtain ⟨vec', tab'⟩ := pr
        obtain ⟨w, hw, hpw⟩ := s5_parseForward_rec hpr hbad
        have hsub := s5_sub_trans (s5_parseDirect_sub hpw) hw
        have hjn' : j < n := by rw [hIn] at hjn; exact hjn
        have hm' : tr (r0 + 1) ⟨j, hjn'⟩ p = some m := by
          rw [← s5_row_getD tr p (r0 + 1) ⟨j, hjn'⟩]; exact hm
        have := hok.2.2 x hx p hp ⟨j, hjn'⟩ (r0 + 1) m (Or.inr rfl) hm' (!c) hsub
        rw [hc x hx] at this
        cases c <;> simp at this
      · simp at hj

  have hT : ∀ jt ∈ ((I.self, I.table) :: (List.range I.n).filterMap fun j =>
        if j = I.self then none
        else match rcv1.getD j none with
          | some m => (parseForward I ctx j m).map fun pr => (j, pr.2)
          | none => none),
      ∀ j : Fin n, j ∉ F → jt.1 = j.val → jt.2 = s.table j := by
    intro jt hjt j hj hjj
    rcases List.mem_cons.1 hjt with rfl | hjt
    · have : j = p := Fin.ext (by rw [← hjj]; rfl)
      subst this; rfl
    · simp only [List.mem_filterMap, List.mem_range] at hjt
      obtain ⟨j', hj'n, hj'⟩ := hjt
      split_ifs at hj' with hjs
      split at hj'
      · rename_i m hm
        obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.1 hj'
        simp only at hjj
        subst hjj
        have hm' : tr (r0 + 1) j p = some m := by
          rw [← s5_row_getD tr p (r0 + 1) j]; exact hm
        rw [hok.2.1 j hj p] at hm'
        cases hm'
        rw [parse_fwd n t mode G vk b F session κ henc proto phase call hproto hphase hcall p j
          (β j) (row tr j r0)] at hpr
        cases hpr
        rfl
      · simp at hj'
  have htab : ∀ (j : Fin n) (e : ℕ × ℕ), e ∈ s.table j → ∃ y : Fin n, e = (y.val, vk y) := by
    intro j e he
    simp only [Setup.table, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨y, hy⟩ := he
    split_ifs at hy
    · exact ⟨y, (Option.some.inj hy).symm⟩
  set Supp := confirmSupp I ctx c rcv0 rcv1 with hSupp
  set Hv : Finset ℕ := (Finset.univ.filter (fun i : Fin n => i ∉ F)).image Fin.val with hHv
  set Cs : Finset ℕ := Supp.filter (fun v => v ∉ Hv) with hCs
  have hmemHv : ∀ v : ℕ, v ∈ Hv ↔ ∃ i : Fin n, i ∉ F ∧ i.val = v := by
    intro v; simp [hHv]

  have hE : ∀ e ∈ confirmConflicts I ctx c rcv0 rcv1, e.1 ∈ Cs ∨ e.2 ∈ Cs := by
    intro e he
    simp only [confirmConflicts, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨jt, hjt, e', he', hcond⟩ := he
    split_ifs at hcond with hc'
    obtain ⟨h1, h2, hne, hk⟩ := hc'
    cases hcond
    have hnot : e'.1 ∉ Hv ∨ jt.1 ∉ Hv := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x, hx, hxv⟩ := (hmemHv _).1 hcon.1
      obtain ⟨j, hj, hjv⟩ := (hmemHv _).1 hcon.2
      have hjt2 := hT jt hjt j hj hjv.symm
      rw [hjt2] at he'
      obtain ⟨y, rfl⟩ := htab j e' he'
      simp only at hxv
      have hyx : y = x := Fin.ext hxv.symm
      subst hyx
      simp only at hk
      rw [hD y hx] at hk
      simp at hk
    rcases hnot with h | h
    · rcases le_total e'.1 jt.1 with hl | hl
      · left; rw [min_eq_left hl]; exact Finset.mem_filter.2 ⟨h1, h⟩
      · right; rw [max_eq_left hl]; exact Finset.mem_filter.2 ⟨h1, h⟩
    · rcases le_total e'.1 jt.1 with hl | hl
      · right; rw [max_eq_right hl]; exact Finset.mem_filter.2 ⟨h2, h⟩
      · left; rw [min_eq_right hl]; exact Finset.mem_filter.2 ⟨h2, h⟩
  have hmmle := hmm.1 _ Cs hE
  have hHvS : Hv ⊆ Supp := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (hmemHv v).1 hv
    exact hS i hi
  have hcardHv : Hv.card + F.card = n := by
    rw [hHv, Finset.card_image_of_injective _ Fin.val_injective]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => i ∉ F)
    simp only [not_not, Finset.card_univ, Fintype.card_fin] at this
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at this
    exact this
  have hsplit : (Supp.filter (fun v => v ∈ Hv)).card + Cs.card = Supp.card :=
    Finset.card_filter_add_card_filter_not _
  have hfilt : Supp.filter (fun v => v ∈ Hv) = Hv := by
    ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hHvS h, h⟩⟩
  rw [hfilt] at hsplit
  show Gen.confirmResult mm I ctx (β p) rcv0 rcv1 = some c
  rw [hc p hp]
  unfold Gen.confirmResult
  rw [if_pos]
  rw [hIn, hIt, ← hSupp]
  omega

theorem confirm_validity (mm : Finset (ℕ × ℕ) → ℕ) (hmm : MatchBound mm) (n t : ℕ)
    (mode : Knowledge) (G : AuthGraph n) (vk : Fin n → ℕ) (hvk : Function.Injective vk)
    (b : Fin n → Bool) (F : Finset (Fin n)) (hF : F.card ≤ t) (session κ : ℕ)
    (henc : (baSetup mode G t vk b F session κ).EncodingOK) (tr : Trace n)
    (proto phase call : ℕ) (hproto : proto ≤ 2) (hphase : phase ≤ t) (hcall : call ≤ 1)
    (r0 : ℕ) (β : Fin n → Bool)
    (hok : CallOK (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β)
    (c : Bool) (hc : ∀ i : Fin n, i ∉ F → β i = c) (p : Fin n) (hp : p ∉ F) :
    confRes mm (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β p = some c :=
  s5_validity mm hmm n t mode G vk hvk b F hF session κ henc tr proto phase call hproto hphase
    hcall r0 β hok c hc p hp

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.SUF

open ShiAuthentication.BA ShiAuthentication.BA.Gen

namespace CC

theorem row_getD {n : ℕ} (tr : Trace n) (p : Fin n) (r : ℕ) (i : Fin n) :
    (row tr p r).getD i.val none = tr r i p := by
  simp [row, List.getD_eq_getElem?_getD]

def fwdVecs (I : LocalInit) (ctx : Msg) (rcv1 : List (Option Msg)) :
    List (List (Option (ℕ × Bool))) :=
  (List.range I.n).filterMap fun j =>
    if j = I.self then none
    else match rcv1.getD j none with
      | some m => (parseForward I ctx j m).map Prod.fst
      | none => none

def tables (I : LocalInit) (ctx : Msg) (rcv1 : List (Option Msg)) : List (ℕ × List (ℕ × ℕ)) :=
  (I.self, I.table) ::
    (List.range I.n).filterMap fun j =>
      if j = I.self then none
      else match rcv1.getD j none with
        | some m => (parseForward I ctx j m).map fun p => (j, p.2)
        | none => none

theorem mem_supp {I : LocalInit} {ctx : Msg} {b : Bool} {rcv0 rcv1 : List (Option Msg)} {x : ℕ}
    (h : x ∈ confirmSupp I ctx b rcv0 rcv1) :
    x < I.n ∧ ∃ k, directRec I ctx b rcv0 x = some (k, b) ∧
      ∀ vec ∈ fwdVecs I ctx rcv1, vec.getD x none ≠ some (k, !b) := by
  unfold confirmSupp at h
  simp only [Finset.mem_filter, Finset.mem_range] at h
  obtain ⟨hx, h⟩ := h
  refine ⟨hx, ?_⟩
  revert h
  rcases hd : directRec I ctx b rcv0 x with _ | ⟨k, b'⟩
  · simp
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_eq_true] at h
    obtain ⟨rfl, -, h2⟩ := h
    refine ⟨k, rfl, fun vec hv => ?_⟩
    have := h2 vec hv
    simpa using this

theorem mem_fwdVecs {I : LocalInit} {ctx : Msg} {rcv1 : List (Option Msg)} {j : ℕ} {m : Msg}
    {vec : List (Option (ℕ × Bool))} {tab : List (ℕ × ℕ)} (hj : j < I.n) (hne : j ≠ I.self)
    (hm : rcv1.getD j none = some m) (hp : parseForward I ctx j m = some (vec, tab)) :
    vec ∈ fwdVecs I ctx rcv1 :=
  List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, by rw [if_neg hne, hm]; simp [hp]⟩

theorem mem_tables_fwd {I : LocalInit} {ctx : Msg} {rcv1 : List (Option Msg)} {j : ℕ} {m : Msg}
    {vec : List (Option (ℕ × Bool))} {tab : List (ℕ × ℕ)} (hj : j < I.n) (hne : j ≠ I.self)
    (hm : rcv1.getD j none = some m) (hp : parseForward I ctx j m = some (vec, tab)) :
    (j, tab) ∈ tables I ctx rcv1 :=
  List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, by rw [if_neg hne, hm]; simp [hp]⟩)

theorem mem_conflicts {I : LocalInit} {ctx : Msg} {b : Bool} {rcv0 rcv1 : List (Option Msg)}
    {x j k k' : ℕ} {tab : List (ℕ × ℕ)} {b' : Bool}
    (htab : (j, tab) ∈ tables I ctx rcv1) (hxk : (x, k') ∈ tab)
    (hx : x ∈ confirmSupp I ctx b rcv0 rcv1) (hj : j ∈ confirmSupp I ctx b rcv0 rcv1)
    (hne : x ≠ j) (hd : directRec I ctx b rcv0 x = some (k, b')) (hk : k' ≠ k) :
    (min x j, max x j) ∈ confirmConflicts I ctx b rcv0 rcv1 := by
  unfold confirmConflicts
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filterMap]
  refine ⟨(j, tab), htab, (x, k'), hxk, ?_⟩
  simp [hx, hj, hne, hd, hk]

theorem quorum (mm : Finset (ℕ × ℕ) → ℕ) (hmm : MatchBound mm) (E : Finset (ℕ × ℕ))
    (S X Y : Finset ℕ) (hXY : Disjoint X Y) (N : ℕ) (hacc : N + mm E ≤ S.card) :
    ∃ Q ⊆ S, N ≤ Q.card ∧ ∀ e ∈ E, ((e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)) →
      e.1 ∉ Q ∨ e.2 ∉ Q := by
  classical
  obtain ⟨K, hK, M, hME, hM, hMK⟩ := konig_nat
    (E.filter fun e => (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)) X Y hXY
    (fun e he => (Finset.mem_filter.1 he).2)
  have hMm : M.card ≤ mm E := hmm.2 E M (hME.trans (Finset.filter_subset _ _)) hM
  refine ⟨S \ K, Finset.sdiff_subset, ?_, ?_⟩
  · have := Finset.card_le_card_sdiff_add_card (s := S) (t := K)
    omega
  · intro e he hb
    rcases hK e (Finset.mem_filter.2 ⟨he, hb⟩) with h | h
    · left; intro h'; exact (Finset.mem_sdiff.1 h').2 h
    · right; intro h'; exact (Finset.mem_sdiff.1 h').2 h

theorem card_filter_val {n : ℕ} (Q : Finset ℕ) (hQ : ∀ x ∈ Q, x < n) :
    (Finset.univ.filter fun i : Fin n => i.val ∈ Q).card = Q.card := by
  refine Finset.card_bij (fun i _ => i.val) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ h => Fin.ext h) (fun x hx => ⟨⟨x, hQ x hx⟩, by simp [hx], rfl⟩)

theorem directRec_honest {n : ℕ} (s : Setup n) (tr : Trace n) (ctx : Msg) (r0 : ℕ)
    (β : Fin n → Bool)
    (hok1 : ∀ i : Fin n, i ∉ s.F → ∀ k : Fin n, tr r0 i k = some (directMsg ctx i.val (s.vk i) (β i)))
    (p x : Fin n) (hx : x ∉ s.F)
    (hpd : parseDirect (directLimit (s.init p)) ctx x.val (directMsg ctx x.val (s.vk x) (β x)) =
      some (s.vk x, β x)) (hpx : x = p → β x = β p) :
    directRec (s.init p) ctx (β p) (row tr p r0) x.val = some (s.vk x, β x) := by
  unfold directRec
  by_cases h : x.val = (s.init p).self
  · have hxp : x = p := Fin.ext h
    subst hxp
    rw [if_pos h]; rfl
  · rw [if_neg h]
    have : (row tr p r0).getD x.val none = tr r0 x p := row_getD tr p r0 x
    rw [this, hok1 x hx p]
    exact hpd

theorem table_mem {n : ℕ} (s : Setup n) (x a : Fin n) (h : s.G.adj x a = true) :
    (x.val, s.vk x) ∈ s.table a := by
  unfold Setup.table
  exact List.mem_filterMap.2 ⟨x, List.mem_finRange x, by simp [h]⟩

end CC

open CC in
theorem confirm_consistency (mm : Finset (ℕ × ℕ) → ℕ) (hmm : MatchBound mm) (n t : ℕ)
    (ht : 2 * t < n) (mode : Knowledge) (G : AuthGraph n) (hG : ThreeSetCondition G t)
    (vk : Fin n → ℕ) (hvk : Function.Injective vk)
    (b : Fin n → Bool) (F : Finset (Fin n)) (hF : F.card ≤ t) (session κ : ℕ)
    (henc : (baSetup mode G t vk b F session κ).EncodingOK) (tr : Trace n)
    (proto phase call : ℕ) (hproto : proto ≤ 2) (hphase : phase ≤ t) (hcall : call ≤ 1)
    (r0 : ℕ) (β : Fin n → Bool)
    (hok : CallOK (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β)
    (p q : Fin n) (hp : p ∉ F) (hq : q ∉ F) (c c' : Bool)
    (hpc : confRes mm (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β p = some c)
    (hqc : confRes mm (baSetup mode G t vk b F session κ) tr
      (cctx (baSetup mode G t vk b F session κ) proto phase call) r0 β q = some c') :
    c = c' := by
  classical
  set s := baSetup mode G t vk b F session κ with hs
  set ctx := cctx s proto phase call with hctx
  obtain ⟨hok1, hok2, -⟩ := hok
  have hPD : ∀ p x : Fin n, ∀ bit, parseDirect (directLimit (s.init p)) ctx x.val
      (directMsg ctx x.val (s.vk x) bit) = some (s.vk x, bit) :=
    fun p x bit => parse_direct n t mode G vk b F session κ henc proto phase call hproto hphase
      hcall p x bit
  have hPF : ∀ p i : Fin n, ∀ bit rcv0, parseForward (s.init p) ctx i.val
      (fwdMsg (s.init i) ctx bit rcv0) =
        some ((List.range n).map (directRec (s.init i) ctx bit rcv0), s.table i) :=
    fun p i bit rcv0 => parse_fwd n t mode G vk b F session κ henc proto phase call hproto hphase
      hcall p i bit rcv0

  let Supp : Fin n → Finset ℕ := fun p =>
    confirmSupp (s.init p) ctx (β p) (row tr p r0) (row tr p (r0 + 1))
  let Γ : Fin n → Finset (ℕ × ℕ) := fun p =>
    confirmConflicts (s.init p) ctx (β p) (row tr p r0) (row tr p (r0 + 1))
  have acc : ∀ p : Fin n, ∀ c, confRes mm s tr ctx r0 β p = some c →
      c = β p ∧ n + mm (Γ p) ≤ (Supp p).card + t := by
    intro p c h
    unfold confRes Gen.confirmResult at h
    split_ifs at h with h1
    · exact ⟨(Option.some.inj h).symm, h1⟩
  have DR : ∀ p x : Fin n, x ∉ F →
      directRec (s.init p) ctx (β p) (row tr p r0) x.val = some (vk x, β x) := by
    intro p x hx
    exact directRec_honest s tr ctx r0 β hok1 p x hx (hPD p x (β x)) (fun h => h ▸ rfl)
  have HS : ∀ p x : Fin n, x ∉ F → x.val ∈ Supp p → β x = β p := by
    intro p x hx hmem
    obtain ⟨-, k, hk, -⟩ := mem_supp hmem
    rw [DR p x hx] at hk
    exact (Prod.mk.inj (Option.some.inj hk)).2
  have HT : ∀ p a : Fin n, a ∉ F →
      (a.val, s.table a) ∈ tables (s.init p) ctx (row tr p (r0 + 1)) := by
    intro p a ha
    by_cases hap : a = p
    · subst hap; exact List.mem_cons_self
    · have hne : a.val ≠ (s.init p).self := fun h => hap (Fin.ext h)
      refine mem_tables_fwd (m := fwdMsg (s.init a) ctx (β a) (row tr a r0)) a.isLt hne ?_
        (hPF p a (β a) (row tr a r0))
      rw [row_getD tr p (r0 + 1) a, hok2 a ha p]
  have HV : ∀ p0 p1 : Fin n, p0 ∉ F → p0 ≠ p1 →
      (List.range n).map (directRec (s.init p0) ctx (β p0) (row tr p0 r0)) ∈
        fwdVecs (s.init p1) ctx (row tr p1 (r0 + 1)) := by
    intro p0 p1 h0 hne
    have hne' : p0.val ≠ (s.init p1).self := fun h => hne (Fin.ext h)
    refine mem_fwdVecs (m := fwdMsg (s.init p0) ctx (β p0) (row tr p0 r0)) p0.isLt hne' ?_
      (hPF p1 p0 (β p0) (row tr p0 r0))
    rw [row_getD tr p1 (r0 + 1) p0, hok2 p0 h0 p1]

  let Hv : Finset ℕ := Fᶜ.image Fin.val
  let Fv : Finset ℕ := F.image Fin.val
  have hdisj : Disjoint Hv Fv := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hv'
    have : j = i := Fin.ext hji
    subst this
    exact (Finset.mem_compl.1 hi) hj

  have QU : ∀ p : Fin n, n + mm (Γ p) ≤ (Supp p).card + t → ∃ Q : Finset (Fin n),
      (∀ i ∈ Q, i.val ∈ Supp p) ∧ n - t ≤ Q.card ∧
      ∀ x ∈ Q, ∀ a ∈ Q, x ∈ F → a ∉ F → (min x.val a.val, max x.val a.val) ∉ Γ p := by
    intro p hacc
    obtain ⟨Q, hQS, hQc, hQe⟩ := quorum mm hmm (Γ p) (Supp p) Hv Fv hdisj (n - t) (by omega)
    have hQn : ∀ x ∈ Q, x < n := fun x hx => (mem_supp (hQS hx)).1
    refine ⟨Finset.univ.filter fun i : Fin n => i.val ∈ Q, ?_, ?_, ?_⟩
    · intro i hi; exact hQS (Finset.mem_filter.1 hi).2
    · rw [card_filter_val Q hQn]; exact hQc
    · intro x hx a ha hxF haF he
      have hxQ := (Finset.mem_filter.1 hx).2
      have haQ := (Finset.mem_filter.1 ha).2
      have hxv : x.val ∈ Fv := Finset.mem_image_of_mem _ hxF
      have hav : a.val ∈ Hv := Finset.mem_image_of_mem _ (Finset.mem_compl.2 haF)
      rcases le_total x.val a.val with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at he
        rcases hQe _ he (Or.inr ⟨hxv, hav⟩) with h | h
        · exact h hxQ
        · exact h haQ
      · rw [min_eq_right hle, max_eq_left hle] at he
        rcases hQe _ he (Or.inl ⟨hav, hxv⟩) with h | h
        · exact h haQ
        · exact h hxQ

  have NK : ∀ (p : Fin n) (Q : Finset (Fin n)), (∀ i ∈ Q, i.val ∈ Supp p) →
      (∀ x ∈ Q, ∀ a ∈ Q, x ∈ F → a ∉ F → (min x.val a.val, max x.val a.val) ∉ Γ p) →
      ∀ x ∈ Q, ∀ a ∈ Q, x ∈ F → a ∉ F → G.adj x a = true →
      directRec (s.init p) ctx (β p) (row tr p r0) x.val = some (vk x, β p) := by
    intro p Q hQS hQe x hx a ha hxF haF hadj
    obtain ⟨-, k, hk, -⟩ := mem_supp (hQS x hx)
    by_cases hkv : k = vk x
    · rw [hk, hkv]
    · exfalso
      have hne : x.val ≠ a.val := fun h => haF (Fin.ext h ▸ hxF)
      exact hQe x hx a ha hxF haF (mem_conflicts (HT p a haF) (table_mem s x a hadj)
        (hQS x hx) (hQS a ha) hne hk (Ne.symm hkv))
  obtain ⟨rfl, haccp⟩ := acc p c hpc
  obtain ⟨rfl, haccq⟩ := acc q c' hqc
  by_contra hne
  have hpq : p ≠ q := fun h => hne (h ▸ rfl)
  obtain ⟨Q0, hQ0S, hQ0c, hQ0e⟩ := QU p haccp
  obtain ⟨Q1, hQ1S, hQ1c, hQ1e⟩ := QU q haccq
  set A := Q0 ∩ Fᶜ with hA
  set B := Q1 ∩ Fᶜ with hB
  set C := Q0 ∩ Q1 with hC
  have hCF : ∀ i ∈ C, i ∈ F := by
    intro i hi
    by_contra hiF
    obtain ⟨h0, h1⟩ := Finset.mem_inter.1 hi
    exact hne ((HS p i hiF (hQ0S i h0)).symm.trans (HS q i hiF (hQ1S i h1)))
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    exact (Finset.mem_compl.1 (Finset.mem_inter.1 hiA).2)
      (hCF i (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hiA).1, (Finset.mem_inter.1 hiB).1⟩))
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro i hiA hiC
    exact (Finset.mem_compl.1 (Finset.mem_inter.1 hiA).2) (hCF i hiC)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro i hiB hiC
    exact (Finset.mem_compl.1 (Finset.mem_inter.1 hiB).2) (hCF i hiC)

  have hFc : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hFn : F.card ≤ n := by simpa using Finset.card_le_univ F
  have hU1 : (Q0 ∪ Fᶜ).card + A.card = Q0.card + Fᶜ.card := Finset.card_union_add_card_inter Q0 Fᶜ
  have hU2 : (Q0 ∪ Q1).card + C.card = Q0.card + Q1.card := Finset.card_union_add_card_inter Q0 Q1
  have hU3 : (Q1 ∪ Fᶜ).card + B.card = Q1.card + Fᶜ.card := Finset.card_union_add_card_inter Q1 Fᶜ
  have hU4 := Finset.card_union_add_card_inter (Q0 ∪ Fᶜ) Q1
  have hle1 : (Q0 ∪ Fᶜ).card ≤ n := by simpa using Finset.card_le_univ (Q0 ∪ Fᶜ)
  have hle2 : (Q0 ∪ Q1).card ≤ n := by simpa using Finset.card_le_univ (Q0 ∪ Q1)
  have hle3 : (Q1 ∪ Fᶜ).card ≤ n := by simpa using Finset.card_le_univ (Q1 ∪ Fᶜ)
  have hle4 : (Q0 ∪ Fᶜ ∪ Q1).card ≤ n := by simpa using Finset.card_le_univ (Q0 ∪ Fᶜ ∪ Q1)
  have hCB : ((Q0 ∪ Fᶜ) ∩ Q1).card = C.card + B.card := by
    have : (Q0 ∪ Fᶜ) ∩ Q1 = C ∪ B := by
      ext i; simp only [hC, hB, Finset.mem_inter, Finset.mem_union]; tauto
    rw [this, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hiC hiB =>
      Finset.disjoint_left.1 hBC hiB hiC)]
  have hCle : C.card ≤ F.card := Finset.card_le_card (fun i hi => hCF i hi)
  have hAle : A.card ≤ n - Q1.card := by
    have : A ⊆ Q1ᶜ := by
      intro i hi
      rw [Finset.mem_compl]; intro hi1
      exact Finset.disjoint_left.1 hAC hi (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hi).1, hi1⟩)
    have := Finset.card_le_card this
    rwa [Finset.card_compl, Fintype.card_fin] at this
  have hBle : B.card ≤ n - Q0.card := by
    have : B ⊆ Q0ᶜ := by
      intro i hi
      rw [Finset.mem_compl]; intro hi0
      exact Finset.disjoint_left.1 hBC hi (Finset.mem_inter.2 ⟨hi0, (Finset.mem_inter.1 hi).1⟩)
    have := Finset.card_le_card this
    rwa [Finset.card_compl, Fintype.card_fin] at this
  obtain ⟨x, hxC, ⟨a0, ha0⟩, ⟨a1, ha1⟩⟩ := hG A B C hAB hAC hBC (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hxF := hCF x hxC
  obtain ⟨hx0, hx1⟩ := Finset.mem_inter.1 hxC
  simp only [Finset.mem_inter, AuthGraph.verifiers, Finset.mem_filter, Finset.mem_univ,
    true_and, hA, hB, Finset.mem_compl] at ha0 ha1
  have hd0 := NK p Q0 hQ0S hQ0e x hx0 a0 ha0.2.1 hxF ha0.2.2 ha0.1
  have hd1 := NK q Q1 hQ1S hQ1e x hx1 a1 ha1.2.1 hxF ha1.2.2 ha1.1
  obtain ⟨-, k, hk, hvec⟩ := mem_supp (hQ1S x hx1)
  rw [hd1] at hk
  have hkv : vk x = k := (Prod.mk.inj (Option.some.inj hk)).1
  have := hvec _ (HV p q hp hpq)
  apply this
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [hd0, ← hkv]
  congr 2
  exact Bool.eq_not_iff.2 hne

end ShiAuthentication.BA.SUF



namespace ShiAuthentication.BA.MS

open ShiAuthentication.BA ShiAuthentication.BA.Gen ShiAuthentication.BA.SUF

theorem ms_matchBound : MatchBound maxMatching := by
  constructor
  · intro E C hC
    unfold maxMatching
    apply Finset.sup_le
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM
    obtain ⟨hME, hMm⟩ := hM
    apply Finset.card_le_card_of_injOn (fun e : ℕ × ℕ => if e.1 ∈ C then e.1 else e.2)
    · intro e he
      have := hC e (hME he)
      simp only
      split_ifs with h
      · exact h
      · exact this.resolve_left h
    · intro e he e' he' hee
      by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := hMm e he e' he' hne
      simp only at hee
      split_ifs at hee <;> contradiction
  · intro E M hME hM
    unfold maxMatching
    exact Finset.le_sup (f := Finset.card) (by simp [hME, hM])

theorem ms_confirmResult_eq (I : LocalInit) (ctx : Msg) (b : Bool) (r0 r1 : List (Option Msg)) :
    confirmResult I ctx b r0 r1 = Gen.confirmResult maxMatching I ctx b r0 r1 := rfl

theorem ms_viewAt_getD {n : ℕ} (tr : Trace n) (p : Fin n) (R r : ℕ) (hr : r < R) :
    (viewAt tr p R).getD r [] = row tr p r := viewAt_getD tr p R r hr

end ShiAuthentication.BA.MS



namespace ShiAuthentication.BA.MS

open ShiAuthentication.BA ShiAuthentication.BA.Gen ShiAuthentication.BA.SUF

variable {n : ℕ}

def gR0 (s : Setup n) (tr : Trace n) (b : Fin n → Bool) (j : Fin n) : Option Bool :=
  confRes maxMatching s tr (cctx s 1 0 0) 0 b j

def gB1 (s : Setup n) (tr : Trace n) (b : Fin n → Bool) (j : Fin n) : Bool :=
  (gR0 s tr b j).getD false

def gR1 (s : Setup n) (tr : Trace n) (b : Fin n → Bool) (j : Fin n) : Option Bool :=
  confRes maxMatching s tr (cctx s 1 0 1) 2 (gB1 s tr b) j

def gRes (s : Setup n) (tr : Trace n) (b : Fin n → Bool) (j : Fin n) : Bool × Bool :=
  ((gR1 s tr b j).getD true, decide (gR0 s tr b j = some false) || decide (gR1 s tr b j = some true))

theorem ms_g_first (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n) (i : Fin n) (R : ℕ) (hR : 2 ≤ R) :
    gbaFirst ((baSetup .localTables G t vk b F session κ).init i) 1 0 (b i) (viewAt tr i R) 0 =
      (gB1 (baSetup .localTables G t vk b F session κ) tr b i,
        decide (gR0 (baSetup .localTables G t vk b F session κ) tr b i = some false)) := by
  simp only [gbaFirst, viewAt_getD tr i R 0 (by omega), viewAt_getD tr i R (0 + 1) (by omega),
    callCtx_init]
  rfl

theorem ms_g_send0 (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (k : Fin n) :
    tr 0 i k = some (directMsg (cctx (baSetup .localTables G t vk b F session κ) 1 0 0) i.val
      (vk i) (b i)) := by
  set s := baSetup .localTables G t vk b F session κ with hs
  have hI_n : (s.init i).n = n := rfl
  have hI_own : (s.init i).ownKey = vk i := rfl
  have hI_self : (s.init i).self = i.val := rfl
  have hI_in : (s.init i).input = some (b i) := rfl
  have hsvk : s.vk i = vk i := rfl
  rw [hrun.1 0 i k hi]
  have hlen := length_viewAt tr i 0
  simp only [honestMsg, PiGBA, hlen, hI_in, Option.getD_some,
    if_pos (show (0:ℕ) < 4 by omega), gbaSend, if_pos (show (0:ℕ) < 2 by omega), confirmSend,
    if_true]
  rw [hI_n, getD_replicate_some _ _ _ k.isLt, Option.map_some, callCtx_init, hI_own, hI_self,
    hsvk, eval_directExpr _ _ _ (noSig_cctx _ _ _ _)]

theorem ms_g_send1 (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (k : Fin n) :
    tr (0 + 1) i k = some (fwdMsg ((baSetup .localTables G t vk b F session κ).init i)
      (cctx (baSetup .localTables G t vk b F session κ) 1 0 0) (b i) (row tr i 0)) := by
  set s := baSetup .localTables G t vk b F session κ with hs
  have hI_n : (s.init i).n = n := rfl
  have hI_in : (s.init i).input = some (b i) := rfl
  rw [hrun.1 (0 + 1) i k hi]
  have hlen := length_viewAt tr i (0 + 1)
  have hrow := viewAt_getD tr i (0 + 1) 0 (by omega)
  have hk : k.val < (s.init i).n := by rw [hI_n]; exact k.isLt
  simp only [honestMsg, PiGBA, hlen, hI_in, Option.getD_some,
    if_pos (show (0 + 1 : ℕ) < 4 by omega), gbaSend, if_pos (show (0 + 1 : ℕ) < 2 by omega)]
  rw [callCtx_init]
  exact (eval_confirmSend_one _ _ (noSig_cctx _ _ _ _) _ _ _ _ hk).trans (by rw [hrow])

theorem ms_g_send2 (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (k : Fin n) :
    tr 2 i k = some (directMsg (cctx (baSetup .localTables G t vk b F session κ) 1 0 1) i.val
      (vk i) (gB1 (baSetup .localTables G t vk b F session κ) tr b i)) := by
  set s := baSetup .localTables G t vk b F session κ with hs
  have hI_n : (s.init i).n = n := rfl
  have hI_own : (s.init i).ownKey = vk i := rfl
  have hI_self : (s.init i).self = i.val := rfl
  have hI_in : (s.init i).input = some (b i) := rfl
  have hsvk : s.vk i = vk i := rfl
  rw [hrun.1 2 i k hi]
  have hlen := length_viewAt tr i 2
  simp only [honestMsg, PiGBA, hlen, hI_in, Option.getD_some,
    if_pos (show (2:ℕ) < 4 by omega), gbaSend, if_neg (show ¬ (2:ℕ) < 2 by omega),
    Nat.sub_self, confirmSend, if_true]
  rw [ms_g_first G t vk b F session κ tr i 2 le_rfl]
  rw [hI_n, getD_replicate_some _ _ _ k.isLt, Option.map_some, callCtx_init, hI_own, hI_self,
    hsvk, eval_directExpr _ _ _ (noSig_cctx _ _ _ _)]

theorem ms_g_send3 (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr)
    (i : Fin n) (hi : i ∉ F) (k : Fin n) :
    tr (2 + 1) i k = some (fwdMsg ((baSetup .localTables G t vk b F session κ).init i)
      (cctx (baSetup .localTables G t vk b F session κ) 1 0 1)
      (gB1 (baSetup .localTables G t vk b F session κ) tr b i) (row tr i 2)) := by
  set s := baSetup .localTables G t vk b F session κ with hs
  have hI_n : (s.init i).n = n := rfl
  have hI_in : (s.init i).input = some (b i) := rfl
  rw [hrun.1 (2 + 1) i k hi]
  have hlen := length_viewAt tr i (2 + 1)
  have hrow := viewAt_getD tr i (2 + 1) 2 (by omega)
  have hk : k.val < (s.init i).n := by rw [hI_n]; exact k.isLt
  simp only [honestMsg, PiGBA, hlen, hI_in, Option.getD_some,
    if_pos (show (2 + 1 : ℕ) < 4 by omega), gbaSend, if_neg (show ¬ (2 + 1 : ℕ) < 2 by omega),
    show (2 + 1 : ℕ) - 2 = 1 by rfl, show (0 : ℕ) + 2 = 2 by rfl]
  rw [ms_g_first G t vk b F session κ tr i (2 + 1) (by omega), callCtx_init]
  exact (eval_confirmSend_one _ _ (noSig_cctx _ _ _ _) _ _ _ _ hk).trans (by rw [hrow])

theorem ms_g_ownSigned (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n) (h : Fin n) (r : ℕ) (w : Msg)
    (hw : OwnSigned PiGBA (baSetup .localTables G t vk b F session κ) tr h r w) :
    w = payload (cctx (baSetup .localTables G t vk b F session κ) 1 0 0) h.val (vk h) (b h) ∨
    w = payload (cctx (baSetup .localTables G t vk b F session κ) 1 0 1) h.val (vk h)
      (gB1 (baSetup .localTables G t vk b F session κ) tr b h) := by
  obtain ⟨k, e, he, a, ha, hev⟩ := hw
  set s := baSetup .localTables G t vk b F session κ with hs
  have hI_in : (s.init h).input = some (b h) := rfl
  have hlen := length_viewAt tr h r
  simp only [PiGBA, hI_in, Option.getD_some, hlen] at he
  split_ifs at he with hlt
  · simp only [gbaSend] at he
    split_ifs at he with h2 h4
    · left
      have := sig_of_confirmSend he ha
      subst this
      rw [← hev, signs_eval_ofPlain _ _ _ (SNoSig_payload _ (SNoSig_callCtx _ _ _ _) _ _ _),
        callCtx_init]
      rfl
    · right
      have := sig_of_confirmSend he ha
      subst this
      rw [← hev, signs_eval_ofPlain _ _ _ (SNoSig_payload _ (SNoSig_callCtx _ _ _ _) _ _ _),
        callCtx_init, ms_g_first G t vk b F session κ tr h r (by omega)]
      rfl
  · simp at he

theorem ms_g_callOK0 (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (hvk : Function.Injective vk)
    (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr) :
    CallOK (baSetup .localTables G t vk b F session κ) tr
      (cctx (baSetup .localTables G t vk b F session κ) 1 0 0) 0 b := by
  refine ⟨fun i hi k => ms_g_send0 G t vk b F session κ tr hrun i hi k,
    fun i hi k => ms_g_send1 G t vk b F session κ tr hrun i hi k, ?_⟩
  intro x hx p hp i r m _ hm b' hsub
  obtain ⟨r', -, hown⟩ := sig_provenance PiGBA (baSetup .localTables G t vk b F session κ)
    hvk tr hrun x hx r i p (Or.inr hp) m hm _ hsub
  rcases ms_g_ownSigned G t vk b F session κ tr x r' _ hown with heq | heq
  · simp only [payload, listMsg, List.foldr, Msg.cons.injEq, Msg.num.injEq, true_and,
      and_true] at heq
    exact bitNum_injective heq.2
  · simp [payload, listMsg, cctx] at heq

theorem ms_g_callOK1 (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (hvk : Function.Injective vk)
    (b : Fin n → Bool) (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr) :
    CallOK (baSetup .localTables G t vk b F session κ) tr
      (cctx (baSetup .localTables G t vk b F session κ) 1 0 1) 2
      (gB1 (baSetup .localTables G t vk b F session κ) tr b) := by
  refine ⟨fun i hi k => ms_g_send2 G t vk b F session κ tr hrun i hi k,
    fun i hi k => ms_g_send3 G t vk b F session κ tr hrun i hi k, ?_⟩
  intro x hx p hp i r m _ hm b' hsub
  obtain ⟨r', -, hown⟩ := sig_provenance PiGBA (baSetup .localTables G t vk b F session κ)
    hvk tr hrun x hx r i p (Or.inr hp) m hm _ hsub
  rcases ms_g_ownSigned G t vk b F session κ tr x r' _ hown with heq | heq
  · simp [payload, listMsg, cctx] at heq
  · simp only [payload, listMsg, List.foldr, Msg.cons.injEq, Msg.num.injEq, true_and,
      and_true] at heq
    exact bitNum_injective heq.2

theorem ms_g_outputs (G : AuthGraph n) (t : ℕ) (vk : Fin n → ℕ) (b : Fin n → Bool)
    (F : Finset (Fin n)) (session κ : ℕ) (tr : Trace n) (j : Fin n) (o : Bool × Bool) :
    Outputs PiGBA (baSetup .localTables G t vk b F session κ) tr j o ↔
      o = gRes (baSetup .localTables G t vk b F session κ) tr b j := by
  set s := baSetup .localTables G t vk b F session κ with hs
  have hI_in : (s.init j).input = some (b j) := rfl
  have key : ∀ r, 4 ≤ r → PiGBA.decide (s.init j) (viewAt tr j r) = some (gRes s tr b j) := by
    intro r hr
    have hf : gbaFirst (s.init j) 1 0 (b j) (viewAt tr j r) 0 =
        (gB1 s tr b j, decide (gR0 s tr b j = some false)) :=
      ms_g_first G t vk b F session κ tr j r (by omega)
    have h2 := viewAt_getD tr j r 2 (by omega)
    have h3 := viewAt_getD tr j r 3 (by omega)
    show (if 4 ≤ (viewAt tr j r).length then
      some (gbaResult (s.init j) 1 0 ((s.init j).input.getD false) (viewAt tr j r) 0) else none) = _
    rw [length_viewAt, if_pos hr, hI_in, Option.getD_some]
    unfold gbaResult
    simp only [hf, show (0:ℕ) + 2 = 2 from rfl, show (0:ℕ) + 3 = 3 from rfl, h2, h3, callCtx_init,
      ms_confirmResult_eq]
    rfl
  have small : ∀ r, r < 4 → PiGBA.decide (s.init j) (viewAt tr j r) = none := by
    intro r hr
    simp only [PiGBA, length_viewAt, if_neg (show ¬ 4 ≤ r by omega)]
  constructor
  · rintro ⟨r, hr, -⟩
    by_cases h4 : 4 ≤ r
    · rw [key r h4] at hr; exact (Option.some.inj hr).symm
    · rw [small r (by omega)] at hr; simp at hr
  · rintro rfl
    exact ⟨4, key 4 le_rfl, fun r' hr' => small r' hr'⟩

end ShiAuthentication.BA.MS



open ShiAuthentication.BA ShiAuthentication.BA.Gen ShiAuthentication.BA.SUF
  ShiAuthentication.BA.MS in
theorem solution (n t : ℕ) (hn : 3 ≤ n) (ht : 2 * t < n) (G : AuthGraph n)
    (hG : ThreeSetCondition G t) (vk : Fin n → ℕ) (hvk : Function.Injective vk)
    (b : Fin n → Bool) (F : Finset (Fin n)) (hF : F.card ≤ t) (session κ : ℕ)
    (henc : (baSetup .localTables G t vk b F session κ).EncodingOK) (tr : Trace n)
    (hrun : IsRun PiGBA (baSetup .localTables G t vk b F session κ) tr) :
    (∀ c : Bool, (∀ j : Fin n, j ∉ F → b j = c) →
      ∀ j : Fin n, j ∉ F → Outputs PiGBA (baSetup .localTables G t vk b F session κ) tr j (c, true)) ∧
    (∀ j : Fin n, j ∉ F → ∀ c : Bool,
      Outputs PiGBA (baSetup .localTables G t vk b F session κ) tr j (c, true) →
      ∀ k : Fin n, k ∉ F → ∃ g : Bool, Outputs PiGBA (baSetup .localTables G t vk b F session κ) tr k (c, g)) := by
  have hok0 := ms_g_callOK0 G t vk hvk b F session κ tr hrun
  have hok1 := ms_g_callOK1 G t vk hvk b F session κ tr hrun
  have val0 := fun (c : Bool) (hc : ∀ i : Fin n, i ∉ F → b i = c) (q : Fin n) (hq : q ∉ F) =>
    confirm_validity maxMatching ms_matchBound n t .localTables G vk hvk b F hF session κ henc tr
      1 0 0 (by omega) (by omega) (by omega) 0 b hok0 c hc q hq
  have val1 := fun (c : Bool) (hc : ∀ i : Fin n, i ∉ F → gB1 (baSetup .localTables G t vk b F session κ) tr b i = c) (q : Fin n)
      (hq : q ∉ F) =>
    confirm_validity maxMatching ms_matchBound n t .localTables G vk hvk b F hF session κ henc tr
      1 0 1 (by omega) (by omega) (by omega) 2 _ hok1 c hc q hq
  have cons0 := fun (p q : Fin n) (hp : p ∉ F) (hq : q ∉ F) (c c' : Bool) =>
    confirm_consistency maxMatching ms_matchBound n t ht .localTables G hG vk hvk b F hF session κ
      henc tr 1 0 0 (by omega) (by omega) (by omega) 0 b hok0 p q hp hq c c'
  have cons1 := fun (p q : Fin n) (hp : p ∉ F) (hq : q ∉ F) (c c' : Bool) =>
    confirm_consistency maxMatching ms_matchBound n t ht .localTables G hG vk hvk b F hF session κ
      henc tr 1 0 1 (by omega) (by omega) (by omega) 2 _ hok1 p q hp hq c c'
  refine ⟨fun c hc j hj => ?_, fun p hp c hpc q hq => ?_⟩
  · rw [ms_g_outputs]
    have h0 : ∀ i : Fin n, i ∉ F → gR0 (baSetup .localTables G t vk b F session κ) tr b i = some c := fun i hi => val0 c hc i hi
    have hb1 : ∀ i : Fin n, i ∉ F → gB1 (baSetup .localTables G t vk b F session κ) tr b i = c := by
      intro i hi; simp only [gB1, h0 i hi, Option.getD_some]
    have h1 : gR1 (baSetup .localTables G t vk b F session κ) tr b j = some c := val1 c hb1 j hj
    simp only [gRes, h1, h0 j hj, Option.getD_some]
    cases c <;> rfl
  · rw [ms_g_outputs] at hpc
    replace hpc := hpc.symm
    refine ⟨(gRes (baSetup .localTables G t vk b F session κ) tr b q).2, ?_⟩
    rw [ms_g_outputs]
    suffices hq1 : (gRes (baSetup .localTables G t vk b F session κ) tr b q).1 = c by
      rw [← hq1]
    simp only [gRes, Prod.mk.injEq, Bool.or_eq_true, decide_eq_true_eq] at hpc ⊢
    obtain ⟨hpv, hpg | hpg⟩ := hpc
    · have hb1 : ∀ i : Fin n, i ∉ F → gB1 (baSetup .localTables G t vk b F session κ) tr b i = false := by
        intro i hi
        unfold gB1
        cases hri : gR0 (baSetup .localTables G t vk b F session κ) tr b i with
        | none => rfl
        | some c' => exact (cons0 p i hp hi false c' hpg hri).symm ▸ rfl
      have h1p : gR1 (baSetup .localTables G t vk b F session κ) tr b p = some false := val1 false hb1 p hp
      have h1q : gR1 (baSetup .localTables G t vk b F session κ) tr b q = some false := val1 false hb1 q hq
      rw [h1p] at hpv
      rw [h1q]
      exact hpv
    · rw [hpg] at hpv
      cases hrq : gR1 (baSetup .localTables G t vk b F session κ) tr b q with
      | none => simpa using hpv
      | some c' => rw [← cons1 p q hp hq true c' hpg hrq]; simpa using hpv
