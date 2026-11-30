-- Prove2me | solution 1 for PalomarZF207.internal_tm_decode_from_scans
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-27T16:53:57.122909+00:00
-- url     : https://prove2.me/submissions/31d071ae-ecc8-4351-9e4a-350534fd0e6a

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_dc.hex_c3.Def_palomar_zf207_internal_tm
import Definitions.hex_a9.hex_d6.Def_palomar_zf207_tm_check
import Definitions.hex_f1.hex_cc.Def_palomar_zf207_internal_rm
import Definitions.hex_12.hex_92.Def_palomar_zf207_tm_gadgets
import Theorems.hex_73.hex_a3.Thm_PalomarZF207_internal_startup_and_linkedHalts
open PalomarZF207
open PalomarZF207History
open PalomarZF207Internal
open PalomarZF207InternalTM
open PalomarZF207TMCheck
open PalomarZF207InternalRM
open PalomarZF207TMGadgets
namespace SolInternalTMDecodeFromScans
private theorem pushValue_comp_lift {V : Type} (σ : Nat → Nat) (s : Nat → V) (x : V) :
    (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
  funext i; cases i <;> rfl
private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (σ : Nat → Nat) (s : Nat → V),
      eval E (rename σ f) s ↔ eval E f (fun i => s (σ i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and p q, σ, s => by simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .or p q, σ, s => by simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .imp p q, σ, s => by simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .all p, σ, s => by
    constructor
    · intro h x; have hx := (eval_rename E p (lift σ) (pushValue s x)).mp (h x); rwa [pushValue_comp_lift] at hx
    · intro h x; apply (eval_rename E p (lift σ) (pushValue s x)).mpr; rw [pushValue_comp_lift]; exact h x
  | .ex p, σ, s => by
    constructor
    · rintro ⟨x, hx⟩; have hx' := (eval_rename E p (lift σ) (pushValue s x)).mp hx; rw [pushValue_comp_lift] at hx'; exact ⟨x, hx'⟩
    · rintro ⟨x, hx⟩; refine ⟨x, (eval_rename E p (lift σ) (pushValue s x)).mpr ?_⟩; rw [pushValue_comp_lift]; exact hx
private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s₁ s₂ : Nat → V),
      Bound f n → (∀ i < n, s₁ i = s₂ i) → (eval E f s₁ ↔ eval E f s₂)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp only [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp only [eval, h i hi, h j hj]
  | .and p q, n, s₁, s₂, ⟨hp, hq⟩, h => by simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .or p q, n, s₁, s₂, ⟨hp, hq⟩, h => by simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .imp p q, n, s₁, s₂, ⟨hp, hq⟩, h => by simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .all p, n, s₁, s₂, hp, h => by
    constructor
    · intro h1 x; exact (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp (h1 x)
    · intro h2 x; exact (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr (h2 x)
  | .ex p, n, s₁, s₂, hp, h => by
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr hx⟩
private def pushParams {V : Type} (s : Nat → V) : List V → Nat → V
  | [] => s
  | x :: xs => pushParams (pushValue s x) xs
private def mkParams {V : Type} (env : Nat → V) : Nat → List V
  | 0 => []
  | n + 1 => env n :: mkParams env n
private theorem mkParams_length {V : Type} (env : Nat → V) : ∀ n, (mkParams env n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (mkParams_length env n)
private theorem pushParams_mkParams_ge {V : Type} (env s : Nat → V) :
    ∀ n k, pushParams s (mkParams env n) (n + k) = s k
  | 0, k => by simp [mkParams, pushParams]
  | n + 1, k => by
    rw [show n + 1 + k = n + (k + 1) by omega]
    show pushParams (pushValue s (env n)) (mkParams env n) (n + (k + 1)) = s k
    rw [pushParams_mkParams_ge env (pushValue s (env n)) n (k + 1)]; rfl
private theorem pushParams_mkParams_lt {V : Type} (env s : Nat → V) :
    ∀ n i, i < n → pushParams s (mkParams env n) i = env i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, hi => by
    show pushParams (pushValue s (env n)) (mkParams env n) i = env i
    by_cases hlt : i < n
    · exact pushParams_mkParams_lt env (pushValue s (env n)) n i hlt
    · have heq : i = n := by omega
      rw [heq]; simpa [pushValue] using pushParams_mkParams_ge env (pushValue s (env n)) n 0
private theorem eval_allPrefix {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula) (s : Nat → V) (xs : List V),
      xs.length = n → eval E (allPrefix n f) s → eval E f (pushParams s xs)
  | 0, _, _, [], _, h => h
  | n + 1, f, s, x :: xs, hlen, h =>
    eval_allPrefix E n f (pushValue s x) xs (Nat.succ.inj hlen) (h x)
section ZFModel
set_option linter.unusedSectionVars false
private class ZFC (V : Type) (E : outParam (V → V → Prop)) : Prop where
  m : Model E
  ne : Nonempty V
  sb : InternalScanBundle E
variable {V : Type} {E : V → V → Prop} [hZFC : ZFC V E]
private abbrev NO {V : Type} := @NatObject V
private abbrev RR {V : Type} := @RegReachV V
private abbrev R9 := @Regs9
private abbrev R9N {V : Type} := @Regs9Nat V
private theorem ax_ext {a b : V}
    (h1 : ∀ z, E z a → E z b) (h2 : ∀ z, E z b → E z a) : a = b := by
  have hAx : Axiom fixedExt := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  exact hZFC.m fixedExt hAx (fun _ => Classical.choice hZFC.ne) a b h1 h2
private theorem ax_empty : ∃ z, Empty E z := by
  have hAx : Axiom fixedEmpty := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  exact hZFC.m fixedEmpty hAx (fun _ => Classical.choice hZFC.ne)
private theorem ax_pair (a b : V) : ∃ p, Pair E a b p := by
  have hAx : Axiom fixedPair := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  obtain ⟨p, hp⟩ := hZFC.m fixedPair hAx (fun _ => Classical.choice hZFC.ne) a b
  exact ⟨p, fun x => ⟨(hp x).1, (hp x).2⟩⟩
private theorem ax_union (u : V) :
    ∃ v, ∀ x, E x v ↔ ∃ y, E y u ∧ E x y := by
  have hAx : Axiom fixedUnion := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  obtain ⟨v, hv⟩ := hZFC.m fixedUnion hAx (fun _ => Classical.choice hZFC.ne) u
  exact ⟨v, fun x => ⟨(hv x).1, (hv x).2⟩⟩
private theorem ax_omega : ∃ w, Omega E w := by
  have hAx : Axiom fixedOmega :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  obtain ⟨w, ⟨⟨z, hz, hzw⟩, hstep⟩, hmin⟩ := hZFC.m fixedOmega hAx (fun _ => Classical.choice hZFC.ne)
  refine ⟨w, ⟨⟨z, hz, hzw⟩, ?_⟩, ?_⟩
  · intro x hxw; obtain ⟨y, hy, hyw⟩ := hstep x hxw; exact ⟨y, fun t => ⟨(hy t).1, (hy t).2⟩, hyw⟩
  · intro a ⟨⟨za, hza, hzaa⟩, hstepa⟩ x hxw
    apply hmin a ⟨⟨za, hza, hzaa⟩, ?_⟩ x hxw
    intro u hua; obtain ⟨y, hy, hya⟩ := hstepa u hua; exact ⟨y, fun t => ⟨(hy t).mp, (hy t).mpr⟩, hya⟩
private theorem ax_foundation {a : V} (hne : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a := by
  have hAx : Axiom fixedFoundation :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
  exact hZFC.m fixedFoundation hAx (fun _ => Classical.choice hZFC.ne) a hne
private theorem ax_sep (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V) (dom : V) :
    ∃ sub, ∀ x, E x sub ↔ E x dom ∧ eval E body (pushValue env x) := by
  have hAx : Axiom (separationSchema n body) := Or.inr (Or.inl ⟨n, body, hB, rfl⟩)
  let s₀ : Nat → V := fun _ => Classical.choice hZFC.ne
  have hSep := eval_allPrefix E n (separationFormula (rename sepIndex body)) s₀
    (mkParams env n) (mkParams_length env n) (hZFC.m (separationSchema n body) hAx s₀)
  obtain ⟨sub, hsub⟩ := hSep dom
  refine ⟨sub, fun x => ?_⟩
  have hEq : eval E (rename sepIndex body)
      (pushValue (pushValue (pushValue (pushParams s₀ (mkParams env n)) dom) sub) x) ↔
      eval E body (pushValue env x) := by
    rw [eval_rename]
    apply eval_congr_bound E body (n + 1) _ _ hB
    intro i hi
    cases i with
    | zero => rfl
    | succ k => exact pushParams_mkParams_lt env s₀ n k (Nat.lt_of_succ_lt_succ hi)
  exact ⟨fun h => let ⟨h1, h2⟩ := (hsub x).1 h; ⟨h1, hEq.mp h2⟩,
         fun ⟨h1, h2⟩ => (hsub x).2 ⟨h1, hEq.mpr h2⟩⟩
private theorem emU {a b : V}
    (ha : Empty E a) (hb : Empty E b) : a = b :=
  ax_ext (fun z hz => False.elim (ha z hz)) (fun z hz => False.elim (hb z hz))
private theorem suU {a b₁ b₂ : V}
    (h1 : Succ E a b₁) (h2 : Succ E a b₂) : b₁ = b₂ :=
  ax_ext (fun z hz => (h2 z).mpr ((h1 z).mp hz)) (fun z hz => (h1 z).mpr ((h2 z).mp hz))
private theorem exists_binUnion (a b : V) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨p, hp⟩ := ax_pair a b
  obtain ⟨u, hu⟩ := ax_union p
  refine ⟨u, fun x => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hyp, hxy⟩; rcases (hp y).mp hyp with rfl | rfl; exact Or.inl hxy; exact Or.inr hxy
  · rintro (hxa | hxb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hxa⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hxb⟩
private theorem exists_insert (s x : V) :
    ∃ t, ∀ y, E y t ↔ E y s ∨ y = x := by
  obtain ⟨sx, hsx⟩ := ax_pair x x
  obtain ⟨u, hu⟩ := exists_binUnion s sx
  refine ⟨u, fun y => ?_⟩
  rw [hu]
  exact ⟨fun h => h.elim Or.inl (fun h2 => (hsx y).mp h2 |>.elim Or.inr Or.inr),
         fun h => h.elim Or.inl (fun h2 => Or.inr ((hsx y).mpr (Or.inl h2)))⟩
private theorem exists_succ (a : V) : ∃ b, Succ E a b :=
  exists_insert a a
private theorem exists_orderedPair (a b : V) :
    ∃ p, OrderedPair E a b p := by
  obtain ⟨aa, haa⟩ := ax_pair a a
  obtain ⟨ab, hab⟩ := ax_pair a b
  obtain ⟨p, hp⟩ := ax_pair aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩
private theorem orderedPair_inj {a b a' b' p : V}
    (h1 : OrderedPair E a b p) (h2 : OrderedPair E a' b' p) : a = a' ∧ b = b' := by
  rcases h1 with ⟨aa, ab, haa, hab, hp1⟩
  rcases h2 with ⟨aa', ab', haa', hab', hp2⟩
  have hmem_aa : aa = aa' ∨ aa = ab' := (hp2 aa).mp ((hp1 aa).mpr (Or.inl rfl))
  have ha_eq : a = a' := by
    rcases hmem_aa with h | h
    · rw [h] at haa; rcases (haa' a).mp ((haa a).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
    · rw [h] at haa; rcases (haa a').mp ((hab' a').mpr (Or.inl rfl)) with rfl | rfl <;> rfl
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  have hmem_ab : ab = aa' ∨ ab = ab' := (hp2 ab).mp ((hp1 ab).mpr (Or.inr rfl))
  rcases hmem_ab with h | h
  · rw [h] at hab
    have hb_eq : b = a := by rcases (haa' b).mp ((hab b).mpr (Or.inr rfl)) with rfl | rfl <;> rfl
    rcases (hp1 ab').mp ((hp2 ab').mpr (Or.inr rfl)) with h' | h'
    · rw [h'] at hab'; have hb' : b' = a := by rcases (haa b').mp ((hab' b').mpr (Or.inr rfl)) with rfl | rfl <;> rfl
      exact hb_eq.trans hb'.symm
    · rw [h', h] at hab'; have hb' : b' = a := by rcases (haa' b').mp ((hab' b').mpr (Or.inr rfl)) with rfl | rfl <;> rfl
      exact hb_eq.trans hb'.symm
  · rw [h] at hab
    rcases (hab' b).mp ((hab b).mpr (Or.inr rfl)) with hba | hbb'
    · by_cases hb'a : b' = a
      · exact hba.trans hb'a.symm
      · rcases (hab b').mp ((hab' b').mpr (Or.inr rfl)) with h1 | h2
        · exact False.elim (hb'a h1)
        · exact h2.symm
    · exact hbb'
private theorem mem_irrefl (x : V) : ¬ E x x := by
  intro hxx
  obtain ⟨s, hs⟩ := ax_pair x x
  obtain ⟨y, hys, hmin⟩ := ax_foundation ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs y).mp hys with rfl | rfl <;> exact hmin y hxx ((hs y).mpr (Or.inl rfl))
private theorem mem_asymm {x y : V} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨s, hs⟩ := ax_pair x y
  obtain ⟨z, hzs, hmin⟩ := ax_foundation ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs z).mp hzs with rfl | rfl
  · exact hmin y hyx ((hs y).mpr (Or.inr rfl))
  · exact hmin x hxy ((hs x).mpr (Or.inl rfl))
private theorem omInd (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V)
    (hbase : ∀ z, Empty E z → eval E body (pushValue env z))
    (hstep : ∀ x y, NO E x → Succ E x y →
      eval E body (pushValue env x) → eval E body (pushValue env y)) :
    ∀ x, NO E x → eval E body (pushValue env x) := by
  intro x ⟨w, hw, hxw⟩
  obtain ⟨sub, hsub⟩ := ax_sep n body hB env w
  have hind : Inductive E sub := by
    constructor
    · obtain ⟨z, hz, hzw⟩ := hw.1.1; exact ⟨z, hz, (hsub z).mpr ⟨hzw, hbase z hz⟩⟩
    · intro u husub
      have ⟨huw, hubody⟩ := (hsub u).mp husub
      obtain ⟨y, huy, hyw⟩ := hw.1.2 u huw
      exact ⟨y, huy, (hsub y).mpr ⟨hyw, hstep u y ⟨w, hw, huw⟩ huy hubody⟩⟩
  exact ((hsub x).mp (hw.2 sub hind x hxw)).2
private def fNot (p : Formula) : Formula := .imp p .bot
private def fIff (p q : Formula) : Formula := .and (.imp p q) (.imp q p)
private def fEmpty (a : Nat) : Formula := .all (fNot (.mem 0 (a + 1)))
private def fSucc (a b : Nat) : Formula :=
  .all (fIff (.mem 0 (b + 1)) (.or (.mem 0 (a + 1)) (.eq 0 (a + 1))))
private def fPair (a b p : Nat) : Formula :=
  .all (fIff (.mem 0 (p + 1)) (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))))
private def fOrderedPair (a b p : Nat) : Formula :=
  .ex (.ex (.and (fPair (a + 2) (a + 2) 1) (.and (fPair (a + 2) (b + 2) 0) (fPair 1 0 (p + 2)))))
private def fAt (f x y : Nat) : Formula :=
  .ex (.and (.mem 0 (f + 1)) (fOrderedPair (x + 1) (y + 1) 0))
private def fFunctionOn (f d : Nat) : Formula :=
  .and
    (.all (.imp (.mem 0 (d + 1)) (.ex (.and (fAt (f + 2) 1 0) (.all (.imp (fAt (f + 3) 2 0) (.eq 0 1)))))))
    (.all (.imp (.mem 0 (f + 1)) (.ex (.ex (.and (.mem 1 (d + 3)) (fOrderedPair 1 0 2))))))
private def fInductive (a : Nat) : Formula :=
  .and (.ex (.and (fEmpty 0) (.mem 0 (a + 1))))
    (.all (.imp (.mem 0 (a + 1)) (.ex (.and (fSucc 1 0) (.mem 0 (a + 2))))))
private def fOmega (w : Nat) : Formula :=
  .and (fInductive w) (.all (.imp (fInductive 0) (.all (.imp (.mem 0 (w + 2)) (.mem 0 1)))))
private def fNatObject (x : Nat) : Formula := .ex (.and (fOmega 0) (.mem (x + 1) 0))
private def fNumeral : Nat → Nat → Formula
  | 0, x => fEmpty x
  | k + 1, x => .ex (.and (fNumeral k 0) (fSucc 0 (x + 1)))
private def fAdd (a b c : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject c)
    (.ex (.ex (.ex (.and (fEmpty 2) (.and (fSucc (b + 3) 1) (.and (fFunctionOn 0 1)
      (.and (fAt 0 2 (a + 3)) (.and (fAt 0 (b + 3) (c + 3))
        (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
          (.all (.imp (.mem 0 (b + 4))
            (.ex (.ex (.ex (.and (fSucc 3 2) (.and (fAt 4 3 1) (.and (fAt 4 2 0) (fSucc 1 0))))))))))))))))))))
private def fMul (a b c : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject c)
    (.ex (.ex (.ex (.and (fEmpty 2) (.and (fSucc (b + 3) 1) (.and (fFunctionOn 0 1)
      (.and (fAt 0 2 2) (.and (fAt 0 (b + 3) (c + 3))
        (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
          (.all (.imp (.mem 0 (b + 4))
            (.ex (.ex (.ex (.and (fSucc 3 2) (.and (fAt 4 3 1) (.and (fAt 4 2 0) (fAdd 1 (a + 7) 0))))))))))))))))))))
private def fCantor (a b z : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject z)
    (.ex (.ex (.ex (.ex (.ex (.ex (.ex
      (.and (fNumeral 2 6) (.and (fAdd (a + 7) (b + 7) 5) (.and (fSucc 5 4)
        (.and (fMul 5 4 3) (.and (fMul 6 (b + 7) 2) (.and (fMul 6 (z + 7) 1)
          (.and (fAdd 3 2 0) (.eq 1 0)))))))))))))))))
private theorem bound_fNot {p : Formula} {n : Nat} (hp : Bound p n) : Bound (fNot p) n := ⟨hp, trivial⟩
private theorem bound_fIff {p q : Formula} {n : Nat} (hp : Bound p n) (hq : Bound q n) : Bound (fIff p q) n := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
private theorem bfE {a n : Nat} (ha : a < n) : Bound (fEmpty a) n := ⟨⟨by omega, by omega⟩, trivial⟩
private theorem bfS {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fSucc a b) n :=
  bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
private theorem bfP {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPair a b p) n :=
  bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
private theorem bfOP {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fOrderedPair a b p) n :=
  ⟨bfP (by omega) (by omega) (by omega), ⟨bfP (by omega) (by omega) (by omega), bfP (by omega) (by omega) (by omega)⟩⟩
private theorem bound_fAt {f x y n : Nat} (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n :=
  ⟨⟨by omega, by omega⟩, bfOP (by omega) (by omega) (by omega)⟩
private theorem bound_fFunctionOn {f d n : Nat} (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n :=
  ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, bfOP (by omega) (by omega) (by omega)⟩⟩⟩
private theorem bound_fInductive {a n : Nat} (ha : a < n) : Bound (fInductive a) n :=
  ⟨⟨bfE (by omega), ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
private theorem bound_fOmega {w n : Nat} (hw : w < n) : Bound (fOmega w) n :=
  ⟨bound_fInductive hw, ⟨bound_fInductive (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
private theorem bfNO {x n : Nat} (hx : x < n) : Bound (fNatObject x) n :=
  ⟨bound_fOmega (by omega), ⟨by omega, by omega⟩⟩
private theorem bound_fNumeral : ∀ {k x n : Nat}, x < n → Bound (fNumeral k x) n
  | 0, _, _, hx => bfE hx
  | k + 1, _, _, hx => ⟨bound_fNumeral (k := k) (by omega), bfS (by omega) (by omega)⟩
private theorem bfA {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n :=
  ⟨bfNO ha, ⟨bfNO hb, ⟨bfNO hc,
    ⟨bfE (by omega), ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
        ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
         ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨bound_fAt (by omega) (by omega) (by omega), bfS (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem bfM {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n :=
  ⟨bfNO ha, ⟨bfNO hb, ⟨bfNO hc,
    ⟨bfE (by omega), ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
        ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
         ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨bound_fAt (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem bfC {a b z n : Nat} (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n :=
  ⟨bfNO ha, ⟨bfNO hb, ⟨bfNO hz,
    ⟨bound_fNumeral (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨bfS (by omega) (by omega),
      ⟨bfM (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fIff (p q : Formula) (s : Nat → V) : eval E (fIff p q) s ↔ (eval E p s ↔ eval E q s) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
private theorem efE (a : Nat) (s : Nat → V) : eval E (fEmpty a) s ↔ Empty E (s a) := Iff.rfl
private theorem efS (a b : Nat) (s : Nat → V) : eval E (fSucc a b) s ↔ Succ E (s a) (s b) :=
  ⟨fun h x => (eval_fIff _ _ _).mp (h x), fun h x => (eval_fIff _ _ _).mpr (h x)⟩
private theorem efP (a b p : Nat) (s : Nat → V) : eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) :=
  ⟨fun h x => (eval_fIff _ _ _).mp (h x), fun h x => (eval_fIff _ _ _).mpr (h x)⟩
private theorem efOP (a b p : Nat) (s : Nat → V) : eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) := by
  constructor
  · rintro ⟨aa, ab, h1, h2, h3⟩; exact ⟨aa, ab, (efP _ _ _ _).mp h1, (efP _ _ _ _).mp h2, (efP _ _ _ _).mp h3⟩
  · rintro ⟨aa, ab, h1, h2, h3⟩; exact ⟨aa, ab, (efP _ _ _ _).mpr h1, (efP _ _ _ _).mpr h2, (efP _ _ _ _).mpr h3⟩
private theorem eval_fAt (f x y : Nat) (s : Nat → V) : eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) :=
  ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, (efOP _ _ _ _).mp h2⟩, fun ⟨p, h1, h2⟩ => ⟨p, h1, (efOP _ _ _ _).mpr h2⟩⟩
private theorem eval_fFunctionOn (f d : Nat) (s : Nat → V) : eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, hu⟩ := h1 x hx; exact ⟨y, (eval_fAt _ _ _ _).mp hy, fun z hz => hu z ((eval_fAt _ _ _ _).mpr hz)⟩
    · obtain ⟨x, y, hx, hp'⟩ := h2 p hp; exact ⟨x, y, hx, (efOP _ _ _ _).mp hp'⟩
  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, hu⟩ := h1 x hx; exact ⟨y, (eval_fAt _ _ _ _).mpr hy, fun z hz => hu z ((eval_fAt _ _ _ _).mp hz)⟩
    · obtain ⟨x, y, hx, hp'⟩ := h2 p hp; exact ⟨x, y, hx, (efOP _ _ _ _).mpr hp'⟩
private theorem eval_fInductive (a : Nat) (s : Nat → V) : eval E (fInductive a) s ↔ Inductive E (s a) := by
  constructor
  · rintro ⟨⟨z, hz, hza⟩, hs⟩; exact ⟨⟨z, hz, hza⟩, fun x hx => let ⟨y, h1, h2⟩ := hs x hx; ⟨y, (efS _ _ _).mp h1, h2⟩⟩
  · rintro ⟨⟨z, hz, hza⟩, hs⟩; exact ⟨⟨z, hz, hza⟩, fun x hx => let ⟨y, h1, h2⟩ := hs x hx; ⟨y, (efS _ _ _).mpr h1, h2⟩⟩
private theorem eval_fOmega (w : Nat) (s : Nat → V) : eval E (fOmega w) s ↔ Omega E (s w) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(eval_fInductive _ _).mp h1, fun a ha x hx => h2 a ((eval_fInductive _ _).mpr ha) x hx⟩,
   fun ⟨h1, h2⟩ => ⟨(eval_fInductive _ _).mpr h1, fun a ha x hx => h2 a ((eval_fInductive _ _).mp ha) x hx⟩⟩
private theorem efNO (x : Nat) (s : Nat → V) : eval E (fNatObject x) s ↔ NO E (s x) :=
  ⟨fun ⟨w, h1, h2⟩ => ⟨w, (eval_fOmega _ _).mp h1, h2⟩, fun ⟨w, h1, h2⟩ => ⟨w, (eval_fOmega _ _).mpr h1, h2⟩⟩
private theorem efN : ∀ (k x : Nat) (s : Nat → V), eval E (fNumeral k x) s ↔ Numeral E k (s x)
  | 0, _, _ => Iff.rfl
  | k + 1, _, _ =>
    ⟨fun ⟨y, h1, h2⟩ => ⟨y, (efN k 0 _).mp h1, (efS _ _ _).mp h2⟩,
     fun ⟨y, h1, h2⟩ => ⟨y, (efN k 0 _).mpr h1, (efS _ _ _).mpr h2⟩⟩
private theorem efA (a b c : Nat) (s : Nat → V) : eval E (fAdd a b c) s ↔ Add E (s a) (s b) (s c) := by
  constructor
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mp ha, (efNO _ _).mp hb, (efNO _ _).mp hc,
      z, dom, f, hz, (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfb,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2, (eval_fAt _ _ _ _).mp h3, (efS _ _ _).mp h4⟩
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb, (efNO _ _).mpr hc,
      z, dom, f, hz, (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfb,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2, (eval_fAt _ _ _ _).mpr h3, (efS _ _ _).mpr h4⟩
private theorem efM (a b c : Nat) (s : Nat → V) : eval E (fMul a b c) s ↔ Mul E (s a) (s b) (s c) := by
  constructor
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mp ha, (efNO _ _).mp hb, (efNO _ _).mp hc,
      z, dom, f, hz, (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfb,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2, (eval_fAt _ _ _ _).mp h3, (efA _ _ _ _).mp h4⟩
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb, (efNO _ _).mpr hc,
      z, dom, f, hz, (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfb,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2, (eval_fAt _ _ _ _).mpr h3, (efA _ _ _ _).mpr h4⟩
private theorem efC (a b z : Nat) (s : Nat → V) : eval E (fCantor a b z) s ↔ Cantor E (s a) (s b) (s z) := by
  constructor
  · rintro ⟨ha, hb, hz, two, sum, next, prod, tb, tz, tot, h2, hadd, hs, hm1, hm2, hm3, ha2, heq⟩
    exact ⟨(efNO _ _).mp ha, (efNO _ _).mp hb, (efNO _ _).mp hz,
      two, sum, next, prod, tb, tz, tot, (efN 2 _ _).mp h2, (efA _ _ _ _).mp hadd,
      (efS _ _ _).mp hs, (efM _ _ _ _).mp hm1, (efM _ _ _ _).mp hm2,
      (efM _ _ _ _).mp hm3, (efA _ _ _ _).mp ha2, heq⟩
  · rintro ⟨ha, hb, hz, two, sum, next, prod, tb, tz, tot, h2, hadd, hs, hm1, hm2, hm3, ha2, heq⟩
    exact ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb, (efNO _ _).mpr hz,
      two, sum, next, prod, tb, tz, tot, (efN 2 _ _).mpr h2, (efA _ _ _ _).mpr hadd,
      (efS _ _ _).mpr hs, (efM _ _ _ _).mpr hm1, (efM _ _ _ _).mpr hm2,
      (efM _ _ _ _).mpr hm3, (efA _ _ _ _).mpr ha2, heq⟩
private theorem nZer {z : V} (hz : Empty E z) : NO E z := by
  obtain ⟨w, hw⟩ := (ax_omega (V := V)); obtain ⟨z', hz', hz'w⟩ := hw.1.1
  rw [emU hz hz']; exact ⟨w, hw, hz'w⟩
private theorem nSuc {x y : V}
    (hx : NO E x) (hxy : Succ E x y) : NO E y := by
  rcases hx with ⟨w, hw, hxw⟩; obtain ⟨y', huy', hy'w⟩ := hw.1.2 x hxw
  rw [suU hxy huy']; exact ⟨w, hw, hy'w⟩
private theorem nat_lt_trans :
    ∀ z, NO E z → ∀ x y, E x y → E y z → E x z := by
  let body : Formula := .all (.all (.imp (.mem 1 0) (.imp (.mem 0 2) (.mem 1 2))))
  exact omInd 0 body
    ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    (fun _ => Classical.choice hZFC.ne)
    (fun z hz _ y _ hyz => False.elim (hz y hyz))
    (fun _ _ _ hzz' ih x y hxy hyz' => by
      rcases (hzz' y).mp hyz' with hyz | rfl
      · exact (hzz' x).mpr (Or.inl (ih x y hxy hyz))
      · exact (hzz' x).mpr (Or.inl hxy))
private theorem nat_zero_le {z : V} (hz : Empty E z) :
    ∀ x, NO E x → z = x ∨ E z x := by
  let body : Formula := .or (.eq 1 0) (.mem 1 0)
  exact omInd 1 body ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ (fun _ => z)
    (fun z' hz' => Or.inl (emU hz hz'))
    (fun _ _ _ hxy ih => by
      dsimp only [body, eval, pushValue] at ih ⊢
      rcases ih with hzx | hzx
      · exact Or.inr ((hxy z).mpr (Or.inr hzx))
      · exact Or.inr ((hxy z).mpr (Or.inl hzx)))
private theorem nat_succ_le_iff {x x' : V}
    (_hx : NO E x) (hxx' : Succ E x x') :
    ∀ y, NO E y → (E x y ↔ x' = y ∨ E x' y) := by
  let body : Formula := fIff (.mem 1 0) (.or (.eq 2 0) (.mem 2 0))
  let env : Nat → V := fun i => if i = 0 then x else x'
  have h := omInd 2 body
    (bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) env
    (fun z hz => (eval_fIff _ _ _).mpr ⟨fun hxz => False.elim (hz x hxz), fun h => by
      dsimp only [eval, pushValue, env] at h
      rcases h with heq | hx'z
      · exact False.elim (hz x (heq ▸ (hxx' x).mpr (Or.inr rfl)))
      · exact False.elim (hz x' hx'z)⟩)
    (fun _ _ _ hyy' ih => by
      have ih' := (eval_fIff _ _ _).mp ih
      apply (eval_fIff _ _ _).mpr
      dsimp only [eval, pushValue, env] at ih' ⊢
      constructor
      · intro hxy'
        rcases (hyy' x).mp hxy' with hxy | hxy
        · rcases ih'.mp hxy with heq | hx'y
          · exact Or.inr ((hyy' x').mpr (Or.inr heq))
          · exact Or.inr ((hyy' x').mpr (Or.inl hx'y))
        · exact Or.inl (suU hxx' (hxy ▸ hyy'))
      · rintro (heq | hx'y')
        · exact heq ▸ (hxx' x).mpr (Or.inr rfl)
        · rcases (hyy' x').mp hx'y' with hx'y | heq
          · exact (hyy' x).mpr (Or.inl (ih'.mpr (Or.inr hx'y)))
          · exact (hyy' x).mpr (Or.inl (ih'.mpr (Or.inl heq))))
  intro y hy; exact (eval_fIff _ _ _).mp (h y hy)
private theorem nTri :
    ∀ x, NO E x → ∀ y, NO E y → E x y ∨ x = y ∨ E y x := by
  intro x hx
  let body : Formula := .or (.mem 1 0) (.or (.eq 1 0) (.mem 0 1))
  exact omInd 1 body ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩ (fun _ => x)
    (fun z hz => by
      dsimp only [body, eval, pushValue]
      rcases nat_zero_le hz x hx with hzx | hzx
      · exact Or.inr (Or.inl hzx.symm)
      · exact Or.inr (Or.inr hzx))
    (fun y _ hy hyy' ih => by
      dsimp only [body, eval, pushValue] at ih ⊢
      rcases ih with hxy | hxy | hyx
      · exact Or.inl ((hyy' x).mpr (Or.inl hxy))
      · exact Or.inl ((hyy' x).mpr (Or.inr hxy))
      · rcases (nat_succ_le_iff hy hyy' x hx).mp hyx with hy'x | hy'x
        · exact Or.inr (Or.inl hy'x.symm)
        · exact Or.inr (Or.inr hy'x))
private theorem nCas :
    ∀ x, NO E x → Empty E x ∨ ∃ p, NO E p ∧ Succ E p x := by
  let body : Formula := .or (fEmpty 0) (.ex (.and (fNatObject 0) (fSucc 0 1)))
  have h := omInd 0 body
    ⟨bfE (by omega), ⟨bfNO (by omega), bfS (by omega) (by omega)⟩⟩
    (fun _ => Classical.choice hZFC.ne)
    (fun _ hz => Or.inl hz)
    (fun x _ hx hxy _ => Or.inr ⟨x, (efNO _ _).mpr hx, (efS _ _ _).mpr hxy⟩)
  intro x hx
  rcases h x hx with hz | ⟨p, hp, hpx⟩
  · exact Or.inl hz
  · exact Or.inr ⟨p, (efNO _ _).mp hp, (efS _ _ _).mp hpx⟩
private theorem functionOn_singleton {z dom a : V}
    (hz : Empty E z) (hdom : Succ E z dom) :
    ∃ f, FunctionOn E f dom ∧ At E f z a ∧ ∀ x y, At E f x y → x = z ∧ y = a := by
  obtain ⟨p, hp⟩ := exists_orderedPair z a
  obtain ⟨f, hf⟩ := ax_pair p p
  have hAt : ∀ x y, At E f x y ↔ x = z ∧ y = a := fun x y =>
    ⟨fun ⟨q, hqf, hq⟩ => by rcases (hf q).mp hqf with rfl | rfl <;> exact orderedPair_inj hq hp,
     fun ⟨rfl, rfl⟩ => ⟨p, (hf p).mpr (Or.inl rfl), hp⟩⟩
  refine ⟨f, ⟨fun x hx => ?_, fun q hq => ?_⟩, (hAt z a).mpr ⟨rfl, rfl⟩, fun x y h => (hAt x y).mp h⟩
  · rcases (hdom x).mp hx with hxz | rfl
    · exact False.elim (hz x hxz)
    · exact ⟨a, (hAt x a).mpr ⟨rfl, rfl⟩, fun w hw => ((hAt x w).mp hw).2⟩
  · rcases (hf q).mp hq with rfl | rfl <;> exact ⟨z, a, (hdom z).mpr (Or.inr rfl), hp⟩
private theorem functionOn_extend {f dom dom' y : V}
    (hfun : FunctionOn E f dom) (hdom' : Succ E dom dom') :
    ∃ f', FunctionOn E f' dom' ∧ (∀ x w, At E f' x w ↔ At E f x w ∨ (x = dom ∧ w = y)) := by
  obtain ⟨p, hp⟩ := exists_orderedPair dom y
  obtain ⟨f', hf'⟩ := exists_insert f p
  have hAt : ∀ x w, At E f' x w ↔ At E f x w ∨ (x = dom ∧ w = y) := fun x w =>
    ⟨fun ⟨q, hqf', hq⟩ => by
      rcases (hf' q).mp hqf' with hqf | rfl
      · exact Or.inl ⟨q, hqf, hq⟩
      · exact Or.inr (orderedPair_inj hq hp),
     fun h => h.elim (fun ⟨q, hqf, hq⟩ => ⟨q, (hf' q).mpr (Or.inl hqf), hq⟩)
       (fun ⟨rfl, rfl⟩ => ⟨p, (hf' p).mpr (Or.inr rfl), hp⟩)⟩
  refine ⟨f', ⟨fun x hx => ?_, fun q hq => ?_⟩, hAt⟩
  · rcases (hdom' x).mp hx with hxdom | rfl
    · obtain ⟨w, hfw, huniq⟩ := hfun.1 x hxdom
      refine ⟨w, (hAt x w).mpr (Or.inl hfw), fun z hz => ?_⟩
      rcases (hAt x z).mp hz with hfz | ⟨hxd, _⟩
      · exact huniq z hfz
      · exact False.elim (mem_irrefl x (hxd ▸ hxdom))
    · refine ⟨y, (hAt x y).mpr (Or.inr ⟨rfl, rfl⟩), fun z hz => ?_⟩
      rcases (hAt x z).mp hz with ⟨q, hqf, hq⟩ | ⟨_, hzy⟩
      · obtain ⟨u, _, hudom, huv⟩ := hfun.2 q hqf
        exact False.elim (mem_irrefl x ((orderedPair_inj hq huv).1 ▸ hudom))
      · exact hzy
  · rcases (hf' q).mp hq with hqf | rfl
    · obtain ⟨u, v, hudom, huv⟩ := hfun.2 q hqf; exact ⟨u, v, (hdom' u).mpr (Or.inl hudom), huv⟩
    · exact ⟨dom, y, (hdom' dom).mpr (Or.inr rfl), hp⟩
private theorem functionOn_at_unique {f dom x y₁ y₂ : V} (hfun : FunctionOn E f dom)
    (hx : E x dom) (h1 : At E f x y₁) (h2 : At E f x y₂) : y₁ = y₂ := by
  obtain ⟨y, _, hu⟩ := hfun.1 x hx
  exact (hu y₁ h1).trans (hu y₂ h2).symm
private theorem adZ {a z : V}
    (ha : NO E a) (hz : Empty E z) : Add E a z a := by
  have hzNat := nZer hz
  obtain ⟨dom, hdom⟩ := exists_succ z
  obtain ⟨f, hfun, hfza, hfat⟩ := functionOn_singleton hz hdom
  exact ⟨ha, hzNat, ha, z, dom, f, hz, hdom, hfun, hfza, hfza,
    fun i x _ h => (hfat i x h).2 ▸ ha, fun i hi => False.elim (hz i hi)⟩
private theorem adS {a b b' c c' : V}
    (habc : Add E a b c) (hbb' : Succ E b b') (hcc' : Succ E c c') : Add E a b' c' := by
  rcases habc with ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
  have hb' := nSuc hb hbb'; have hc' := nSuc hc hcc'
  have := suU hdom hbb'; subst this
  obtain ⟨dom', hdom'⟩ := exists_succ dom
  obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hfun hdom'
  refine ⟨ha, hb', hc', z, dom', f', hz, hdom', hfun',
    (hf'at z a).mpr (Or.inl hf0), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), fun i x _ hfix => ?_, fun i hi => ?_⟩
  · rcases (hf'at i x).mp hfix with ⟨q, hqf, hq⟩ | ⟨_, rfl⟩
    · obtain ⟨u, v, hud, huv⟩ := hfun.2 q hqf; rw [(orderedPair_inj hq huv).2]; exact hnat u v hud ⟨q, hqf, huv⟩
    · exact hc'
  · rcases (hbb' i).mp hi with hib | rfl
    · obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hib
      exact ⟨j, x, y, h1, (hf'at i x).mpr (Or.inl h2), (hf'at j y).mpr (Or.inl h3), h4⟩
    · exact ⟨dom, c, c', hbb', (hf'at i c).mpr (Or.inl hfb), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), hcc'⟩
private theorem add_exists {a : V} (ha : NO E a) :
    ∀ b, NO E b → ∃ c, Add E a b c := by
  let body : Formula := .ex (fAdd 2 1 0)
  have h := omInd 1 body (bfA (by omega) (by omega) (by omega)) (fun _ => a)
    (fun z hz => ⟨a, (efA _ _ _ _).mpr (adZ ha hz)⟩)
    (fun b _ _ hbb' ⟨c, hc⟩ => by
      have habc : Add E a b c := (efA _ _ _ _).mp hc
      obtain ⟨c', hcc'⟩ := exists_succ c
      exact ⟨c', (efA _ _ _ _).mpr (adS habc hbb' hcc')⟩)
  intro b hb; obtain ⟨c, hc⟩ := h b hb; exact ⟨c, (efA _ _ _ _).mp hc⟩
private theorem adU {a b c₁ c₂ : V}
    (h1 : Add E a b c₁) (h2 : Add E a b c₂) : c₁ = c₂ := by
  rcases h1 with ⟨_, hb, _, z1, dom1, f1, hz1, hdom1, hfun1, hf10, hf1b, _, hstep1⟩
  rcases h2 with ⟨_, _, _, z2, dom2, f2, hz2, hdom2, hfun2, hf20, hf2b, _, hstep2⟩
  have := emU hz1 hz2; subst this
  have := suU hdom1 hdom2; subst this
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  let env : Nat → V := fun k => if k = 0 then dom1 else if k = 1 then f1 else f2
  have hAgree := omInd 3 body
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩ env
    (fun z hz _ x y hx hy => by
      have := emU hz hz1; subst this
      have hzd : E z dom1 := (hdom1 z).mpr (by rcases nat_zero_le hz b hb with rfl | h; exact Or.inr rfl; exact Or.inl h)
      exact (functionOn_at_unique hfun1 hzd ((eval_fAt _ _ _ _).mp hx) hf10).trans
        (functionOn_at_unique hfun2 hzd ((eval_fAt _ _ _ _).mp hy) hf20).symm)
    (fun i j _ hij ih hjd x y hx hy => by
      have hib : E i b := by
        rcases (hdom1 j).mp hjd with hjb | rfl
        · exact nat_lt_trans b hb i j ((hij i).mpr (Or.inr rfl)) hjb
        · exact (hij i).mpr (Or.inr rfl)
      obtain ⟨j1, x1, y1, hij1, hf1i, hf1j, hxy1⟩ := hstep1 i hib
      obtain ⟨j2, x2, y2, hij2, hf2i, hf2j, hxy2⟩ := hstep2 i hib
      have := suU hij1 hij; subst this
      have := suU hij2 hij; subst this
      have hid : E i dom1 := (hdom1 i).mpr (Or.inl hib)
      have hx12 : x1 = x2 := ih hid x1 x2 ((eval_fAt _ _ _ _).mpr hf1i) ((eval_fAt _ _ _ _).mpr hf2i)
      subst hx12
      have hy12 : y1 = y2 := suU hxy1 hxy2
      exact (functionOn_at_unique hfun1 hjd ((eval_fAt _ _ _ _).mp hx) hf1j).trans
        (hy12.trans (functionOn_at_unique hfun2 hjd ((eval_fAt _ _ _ _).mp hy) hf2j).symm))
  exact hAgree b hb ((hdom1 b).mpr (Or.inr rfl)) c₁ c₂ ((eval_fAt _ _ _ _).mpr hf1b) ((eval_fAt _ _ _ _).mpr hf2b)
private theorem muZ {a z : V}
    (ha : NO E a) (hz : Empty E z) : Mul E a z z := by
  have hzNat := nZer hz
  obtain ⟨dom, hdom⟩ := exists_succ z
  obtain ⟨f, hfun, hfzz, hfat⟩ := functionOn_singleton hz hdom
  exact ⟨ha, hzNat, hzNat, z, dom, f, hz, hdom, hfun, hfzz, hfzz,
    fun i x _ h => (hfat i x h).2 ▸ hzNat, fun i hi => False.elim (hz i hi)⟩
private theorem muS {a b b' c c' : V}
    (habc : Mul E a b c) (hbb' : Succ E b b') (hadd : Add E c a c') : Mul E a b' c' := by
  rcases habc with ⟨ha, hb, _, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
  have hb' := nSuc hb hbb'; have hc' := hadd.2.2.1
  have := suU hdom hbb'; subst this
  obtain ⟨dom', hdom'⟩ := exists_succ dom
  obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hfun hdom'
  refine ⟨ha, hb', hc', z, dom', f', hz, hdom', hfun',
    (hf'at z z).mpr (Or.inl hf0), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), fun i x _ hfix => ?_, fun i hi => ?_⟩
  · rcases (hf'at i x).mp hfix with ⟨q, hqf, hq⟩ | ⟨_, rfl⟩
    · obtain ⟨u, v, hud, huv⟩ := hfun.2 q hqf; rw [(orderedPair_inj hq huv).2]; exact hnat u v hud ⟨q, hqf, huv⟩
    · exact hc'
  · rcases (hbb' i).mp hi with hib | rfl
    · obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hib
      exact ⟨j, x, y, h1, (hf'at i x).mpr (Or.inl h2), (hf'at j y).mpr (Or.inl h3), h4⟩
    · exact ⟨dom, c, c', hbb', (hf'at i c).mpr (Or.inl hfb), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), hadd⟩
private theorem mul_exists {a : V} (ha : NO E a) :
    ∀ b, NO E b → ∃ c, Mul E a b c := by
  let body : Formula := .ex (fMul 2 1 0)
  have h := omInd 1 body (bfM (by omega) (by omega) (by omega)) (fun _ => a)
    (fun z hz => ⟨z, (efM _ _ _ _).mpr (muZ ha hz)⟩)
    (fun b _ _ hbb' ⟨c, hc⟩ => by
      have hm : Mul E a b c := (efM _ _ _ _).mp hc
      obtain ⟨c', hadd⟩ := add_exists hm.2.2.1 a ha
      exact ⟨c', (efM _ _ _ _).mpr (muS hm hbb' hadd)⟩)
  intro b hb; obtain ⟨c, hc⟩ := h b hb; exact ⟨c, (efM _ _ _ _).mp hc⟩
private theorem muU {a b c₁ c₂ : V}
    (h1 : Mul E a b c₁) (h2 : Mul E a b c₂) : c₁ = c₂ := by
  rcases h1 with ⟨_, hb, _, z1, dom1, f1, hz1, hdom1, hfun1, hf10, hf1b, _, hstep1⟩
  rcases h2 with ⟨_, _, _, z2, dom2, f2, hz2, hdom2, hfun2, hf20, hf2b, _, hstep2⟩
  have := emU hz1 hz2; subst this
  have := suU hdom1 hdom2; subst this
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  let env : Nat → V := fun k => if k = 0 then dom1 else if k = 1 then f1 else f2
  have hAgree := omInd 3 body
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩ env
    (fun z hz _ x y hx hy => by
      have := emU hz hz1; subst this
      have hzd : E z dom1 := (hdom1 z).mpr (by rcases nat_zero_le hz b hb with rfl | h; exact Or.inr rfl; exact Or.inl h)
      exact (functionOn_at_unique hfun1 hzd ((eval_fAt _ _ _ _).mp hx) hf10).trans
        (functionOn_at_unique hfun2 hzd ((eval_fAt _ _ _ _).mp hy) hf20).symm)
    (fun i j _ hij ih hjd x y hx hy => by
      have hib : E i b := by
        rcases (hdom1 j).mp hjd with hjb | rfl
        · exact nat_lt_trans b hb i j ((hij i).mpr (Or.inr rfl)) hjb
        · exact (hij i).mpr (Or.inr rfl)
      obtain ⟨j1, x1, y1, hij1, hf1i, hf1j, hxy1⟩ := hstep1 i hib
      obtain ⟨j2, x2, y2, hij2, hf2i, hf2j, hxy2⟩ := hstep2 i hib
      have := suU hij1 hij; subst this
      have := suU hij2 hij; subst this
      have hid : E i dom1 := (hdom1 i).mpr (Or.inl hib)
      have hx12 : x1 = x2 := ih hid x1 x2 ((eval_fAt _ _ _ _).mpr hf1i) ((eval_fAt _ _ _ _).mpr hf2i)
      subst hx12
      have hy12 : y1 = y2 := adU hxy1 hxy2
      exact (functionOn_at_unique hfun1 hjd ((eval_fAt _ _ _ _).mp hx) hf1j).trans
        (hy12.trans (functionOn_at_unique hfun2 hjd ((eval_fAt _ _ _ _).mp hy) hf2j).symm))
  exact hAgree b hb ((hdom1 b).mpr (Or.inr rfl)) c₁ c₂ ((eval_fAt _ _ _ _).mpr hf1b) ((eval_fAt _ _ _ _).mpr hf2b)
private noncomputable def zV : V := Classical.choose ((ax_empty (V := V)))
private theorem zE : Empty E (zV) := Classical.choose_spec ((ax_empty (V := V)))
private theorem zN : NO E (zV) := nZer (zE)
private noncomputable def sV (a : V) : V := Classical.choose (exists_succ a)
private theorem sVS (a : V) : Succ E a (sV a) := Classical.choose_spec (exists_succ a)
private theorem sVN {a : V} (ha : NO E a) : NO E (sV a) :=
  nSuc ha (sVS a)
private noncomputable def nV : Nat → V
  | 0 => zV
  | k + 1 => sV (nV k)
private theorem nVnm : ∀ k, Numeral E k (nV k)
  | 0 => zE
  | k + 1 => ⟨nV k, nVnm k, sVS _⟩
private theorem nVN : ∀ k, NO E (nV k)
  | 0 => zN
  | k + 1 => sVN (nVN k)
private theorem nmU : ∀ {k x y}, Numeral E k x → Numeral E k y → x = y
  | 0, _, _, hx, hy => emU hx hy
  | k + 1, _, _, ⟨x', hx', hsx⟩, ⟨y', hy', hsy⟩ => by
    rw [nmU hx' hy'] at hsx; exact suU hsx hsy
open Classical in
private noncomputable def aV (a b : V) : V :=
  if h : NO E a ∧ NO E b then Classical.choose (add_exists h.1 b h.2) else zV
private theorem aVS {a b : V} (ha : NO E a) (hb : NO E b) :
    Add E a b (aV a b) := by
  classical
  unfold aV; rw [dif_pos ⟨ha, hb⟩]; exact Classical.choose_spec (add_exists ha b hb)
private theorem aVN {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (aV a b) := (aVS ha hb).2.2.1
private theorem aIff {a b c : V} (ha : NO E a) (hb : NO E b) :
    Add E a b c ↔ c = aV a b :=
  ⟨fun h => adU h (aVS ha hb), fun h => h ▸ aVS ha hb⟩
private theorem aVz {a : V} (ha : NO E a) :
    aV a (zV) = a :=
  adU (aVS ha (zN)) (adZ ha (zE))
private theorem aVs {a b : V} (ha : NO E a) (hb : NO E b) :
    aV a (sV b) = sV (aV a b) :=
  adU (aVS ha (sVN hb))
    (adS (aVS ha hb) (sVS b) (sVS _))
open Classical in
private noncomputable def mV (a b : V) : V :=
  if h : NO E a ∧ NO E b then Classical.choose (mul_exists h.1 b h.2) else zV
private theorem mVS {a b : V} (ha : NO E a) (hb : NO E b) :
    Mul E a b (mV a b) := by
  classical
  unfold mV; rw [dif_pos ⟨ha, hb⟩]; exact Classical.choose_spec (mul_exists ha b hb)
private theorem mVN {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (mV a b) := (mVS ha hb).2.2.1
private theorem mIff {a b c : V} (ha : NO E a) (hb : NO E b) :
    Mul E a b c ↔ c = mV a b :=
  ⟨fun h => muU h (mVS ha hb), fun h => h ▸ mVS ha hb⟩
private theorem mVz {a : V} (ha : NO E a) :
    mV a (zV) = zV :=
  muU (mVS ha (zN)) (muZ ha (zE))
private theorem mVs {a b : V} (ha : NO E a) (hb : NO E b) :
    mV a (sV b) = aV (mV a b) a :=
  muU (mVS ha (sVN hb))
    (muS (mVS ha hb) (sVS b) (aVS (mVN ha hb) ha))
private theorem addV_numV (a : Nat) :
    ∀ b, aV (nV a : V) (nV b : V) = nV (a + b)
  | 0 => aVz (nVN a)
  | b + 1 => by
    rw [show nV (b + 1) = sV (nV b) from rfl,
      aVs (nVN a) (nVN b), addV_numV a b]; rfl
private theorem addV_le_left {a : V} (ha : NO E a) :
    ∀ b, NO E b → (a = aV a b ∨ E a (aV a b)) := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (.or (.eq 2 0) (.mem 2 0)))
  have h := omInd 1 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩ (fun _ => a)
    (fun z hz => ⟨a, (efA _ _ _ _).mpr (adZ ha hz), Or.inl rfl⟩)
    (fun b _ _ hbb' ⟨c, hc, hle⟩ => by
      have habc : Add E a b c := (efA _ _ _ _).mp hc
      obtain ⟨c', hcc'⟩ := exists_succ c
      refine ⟨c', (efA _ _ _ _).mpr (adS habc hbb' hcc'), Or.inr ?_⟩
      dsimp only [eval, pushValue] at hle ⊢
      rcases hle with rfl | hac
      · exact (hcc' a).mpr (Or.inr rfl)
      · exact (hcc' a).mpr (Or.inl hac))
  intro b hb
  obtain ⟨c, hc, hle⟩ := h b hb
  have heq : c = aV a b := (aIff ha hb).mp ((efA _ _ _ _).mp hc)
  dsimp only [eval, pushValue] at hle; rwa [← heq]
private theorem zaV :
    ∀ a, NO E a → aV (zV) a = a := by
  let body : Formula := fAdd 1 0 0
  have h := omInd 1 body (bfA (by omega) (by omega) (by omega)) (fun _ => (zV : V))
    (fun z hz => by
      rw [emU hz (zE)]
      exact (efA _ _ _ _).mpr (adZ (zN) (zE)))
    (fun x _ _ hxy ih => by
      have h1 : Add E (zV) x x := (efA _ _ _ _).mp ih
      exact (efA _ _ _ _).mpr (adS h1 hxy hxy))
  intro a ha; exact ((aIff (zN) ha).mp ((efA _ _ _ _).mp (h a ha))).symm
private theorem saV {a : V} (ha : NO E a) :
    ∀ b, NO E b → aV (sV a) b = sV (aV a b) := by
  let body : Formula := .ex (.ex (.and (fAdd 3 2 1) (.and (fSucc 1 0) (fAdd 4 2 0))))
  let env : Nat → V := fun i => if i = 0 then a else sV a
  have h := omInd 2 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨bfS (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩ env
    (fun z hz => ⟨a, sV a, (efA _ _ _ _).mpr (adZ ha hz),
      (efS _ _ _).mpr (sVS a),
      (efA _ _ _ _).mpr (adZ (sVN ha) hz)⟩)
    (fun b _ _ hbb' ⟨c, c', h1, h2, h3⟩ => by
      have h1' : Add E a b c := (efA _ _ _ _).mp h1
      have h2' : Succ E c c' := (efS _ _ _).mp h2
      have h3' : Add E (sV a) b c' := (efA _ _ _ _).mp h3
      obtain ⟨c'', hc''⟩ := exists_succ c'
      exact ⟨c', c'', (efA _ _ _ _).mpr (adS h1' hbb' h2'),
        (efS _ _ _).mpr hc'', (efA _ _ _ _).mpr (adS h3' hbb' hc'')⟩)
  intro b hb
  obtain ⟨c, c', h1, h2, h3⟩ := h b hb
  have hc : c = aV a b := (aIff ha hb).mp ((efA _ _ _ _).mp h1)
  have hc' : c' = sV c := suU ((efS _ _ _).mp h2) (sVS c)
  have h3' : c' = aV (sV a) b := (aIff (sVN ha) hb).mp ((efA _ _ _ _).mp h3)
  rw [← h3', hc', hc]
private theorem aVc {a : V} (ha : NO E a) :
    ∀ b, NO E b → aV a b = aV b a := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (fAdd 1 2 0))
  have h := omInd 1 body ⟨bfA (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩ (fun _ => a)
    (fun z hz => by
      have hzeq : z = zV := emU hz (zE)
      refine ⟨a, (efA _ _ _ _).mpr (adZ ha hz), (efA _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]; rw [hzeq]
      have hspec := aVS (zN) ha
      rwa [zaV a ha] at hspec)
    (fun b b' hb hbb' ⟨c, h1, h2⟩ => by
      have hb' := suU hbb' (sVS b); subst hb'
      have h1' : Add E a b c := (efA _ _ _ _).mp h1
      have h2' : Add E b a c := (efA _ _ _ _).mp h2
      have hc2 : c = aV b a := (aIff hb ha).mp h2'
      refine ⟨sV c, (efA _ _ _ _).mpr (adS h1' hbb' (sVS c)),
        (efA _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]
      have hss := saV hb a ha
      rw [← hc2] at hss; rw [← hss]; exact aVS (sVN hb) ha)
  intro b hb
  obtain ⟨c, h1, h2⟩ := h b hb
  exact ((aIff ha hb).mp ((efA _ _ _ _).mp h1)).symm.trans
    ((aIff hb ha).mp ((efA _ _ _ _).mp h2))
private theorem aVa {a b : V} (ha : NO E a) (hb : NO E b) :
    ∀ c, NO E c → aV (aV a b) c = aV a (aV b c) := by
  let body : Formula := .ex (.ex (.and (fAdd 4 2 1) (.and (fAdd 3 1 0) (fAdd 5 2 0))))
  let env : Nat → V := fun i => if i = 0 then a else if i = 1 then b else aV a b
  have h := omInd 3 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩ env
    (fun z hz => ⟨b, aV a b, (efA _ _ _ _).mpr (adZ hb hz),
      (efA _ _ _ _).mpr (aVS ha hb),
      (efA _ _ _ _).mpr (adZ (aVN ha hb) hz)⟩)
    (fun c _ _ hcc' ⟨bc, abc, h1, h2, h3⟩ => by
      have h1' : Add E b c bc := (efA _ _ _ _).mp h1
      have h2' : Add E a bc abc := (efA _ _ _ _).mp h2
      have h3' : Add E (aV a b) c abc := (efA _ _ _ _).mp h3
      obtain ⟨bc', hbc'⟩ := exists_succ bc
      obtain ⟨abc', habc'⟩ := exists_succ abc
      exact ⟨bc', abc', (efA _ _ _ _).mpr (adS h1' hcc' hbc'),
        (efA _ _ _ _).mpr (adS h2' hbc' habc'),
        (efA _ _ _ _).mpr (adS h3' hcc' habc')⟩)
  intro c hc
  obtain ⟨bc, abc, h1, h2, h3⟩ := h c hc
  have hbc : bc = aV b c := (aIff hb hc).mp ((efA _ _ _ _).mp h1)
  have h2' : abc = aV a bc := (aIff ha (hbc ▸ aVN hb hc)).mp ((efA _ _ _ _).mp h2)
  have h3' : abc = aV (aV a b) c := (aIff (aVN ha hb) hc).mp ((efA _ _ _ _).mp h3)
  rw [← h3', h2', hbc]
private theorem addV_lt_addV_left {a : V} (ha : NO E a) :
    ∀ c, NO E c → ∀ b, NO E b → E b c → E (aV a b) (aV a c) := by
  let body : Formula := .all (.imp (fNatObject 0) (.imp (.mem 0 1)
    (.ex (.ex (.and (fAdd 4 2 1) (.and (fAdd 4 3 0) (.mem 1 0)))))))
  have h := omInd 1 body
    ⟨bfNO (by omega), ⟨⟨by omega, by omega⟩,
      ⟨bfA (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩⟩ (fun _ => a)
    (fun z hz _ _ hbz => False.elim (hz _ hbz))
    (fun c c' hc hcc' ih b hb0 hbc' => by
      have hb : NO E b := (efNO _ _).mp hb0
      have hc'eq := suU hcc' (sVS c); subst hc'eq
      dsimp only [eval, pushValue] at hbc'
      rcases (hcc' b).mp hbc' with hbc | rfl
      · obtain ⟨ab, ac, h1, h2, hlt⟩ := ih b ((efNO _ _).mpr hb) hbc
        have h1' : Add E a b ab := (efA _ _ _ _).mp h1
        have h2' : Add E a c ac := (efA _ _ _ _).mp h2
        have hac : ac = aV a c := (aIff ha hc).mp h2'
        refine ⟨ab, sV ac, (efA _ _ _ _).mpr h1', (efA _ _ _ _).mpr ?_, (sVS ac ab).mpr (Or.inl hlt)⟩
        dsimp only [pushValue]
        rw [hac, ← aVs ha hc]; exact aVS ha (sVN hc)
      · refine ⟨aV a b, sV (aV a b), (efA _ _ _ _).mpr (aVS ha hb),
          (efA _ _ _ _).mpr ?_, (sVS _ _).mpr (Or.inr rfl)⟩
        dsimp only [pushValue]
        rw [← aVs ha hb]; exact aVS ha (sVN hb))
  intro c hc b hb hbc
  obtain ⟨ab, ac, h1, h2, hlt⟩ := h c hc b ((efNO _ _).mpr hb) hbc
  have hab : ab = aV a b := (aIff ha hb).mp ((efA _ _ _ _).mp h1)
  have hac : ac = aV a c := (aIff ha hc).mp ((efA _ _ _ _).mp h2)
  dsimp only [eval, pushValue] at hlt; rwa [← hab, ← hac]
private theorem addV_cancel_left {a b c : V}
    (ha : NO E a) (hb : NO E b) (hc : NO E c)
    (heq : aV a b = aV a c) : b = c := by
  rcases nTri b hb c hc with hlt | rfl | hgt
  · exact False.elim (mem_irrefl _ (heq ▸ addV_lt_addV_left ha c hc b hb hlt))
  · rfl
  · exact False.elim (mem_irrefl _ (heq ▸ addV_lt_addV_left ha b hb c hc hgt))
private theorem aVLd {a b : V} (ha : NO E a) (hb : NO E b) :
    ∀ c, NO E c → mV a (aV b c) = aV (mV a b) (mV a c) := by
  let body : Formula := .ex (.ex (.ex (.and (fAdd 5 3 2) (.and (fMul 4 3 1) (.and (fMul 4 2 0) (fAdd 6 1 0))))))
  let env : Nat → V := fun i => if i = 0 then a else if i = 1 then b else mV a b
  have h := omInd 3 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
      ⟨bfM (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩ env
    (fun z hz =>
      ⟨b, z, mV a b, (efA _ _ _ _).mpr (adZ hb hz),
        (efM _ _ _ _).mpr (muZ ha hz),
        (efM _ _ _ _).mpr (mVS ha hb),
        (efA _ _ _ _).mpr (adZ (mVN ha hb) hz)⟩)
    (fun c c' hc hcc' ⟨bc, ac, abc, h1, h2, h3, h4⟩ => by
      have hc'eq := suU hcc' (sVS c); subst hc'eq
      have h1' : Add E b c bc := (efA _ _ _ _).mp h1
      have h2' : Mul E a c ac := (efM _ _ _ _).mp h2
      have h3' : Mul E a bc abc := (efM _ _ _ _).mp h3
      have h4'' : Add E (mV a b) ac abc := (efA _ _ _ _).mp h4
      have hbc : bc = aV b c := (aIff hb hc).mp h1'
      have hac : ac = mV a c := (mIff ha hc).mp h2'
      have habc : abc = mV a bc := (mIff ha (hbc ▸ aVN hb hc)).mp h3'
      have h4' : abc = aV (mV a b) ac := (aIff (mVN ha hb) (hac ▸ mVN ha hc)).mp h4''
      refine ⟨sV bc, aV ac a, aV abc a,
        (efA _ _ _ _).mpr (adS h1' hcc' (sVS bc)),
        (efM _ _ _ _).mpr (muS h2' hcc' (aVS (hac ▸ mVN ha hc) ha)),
        (efM _ _ _ _).mpr (muS h3' (sVS bc)
          (aVS (habc ▸ mVN ha (hbc ▸ aVN hb hc)) ha)),
        (efA _ _ _ _).mpr ?_⟩
      dsimp only [pushValue, env]
      rw [h4', aVa (mVN ha hb) (hac ▸ mVN ha hc) a ha]
      exact aVS (mVN ha hb) (aVN (hac ▸ mVN ha hc) ha))
  intro c hc
  obtain ⟨bc, ac, abc, h1, h2, h3, h4⟩ := h c hc
  have hbc : bc = aV b c := (aIff hb hc).mp ((efA _ _ _ _).mp h1)
  have hac : ac = mV a c := (mIff ha hc).mp ((efM _ _ _ _).mp h2)
  have h3' : abc = mV a bc := (mIff ha (hbc ▸ aVN hb hc)).mp ((efM _ _ _ _).mp h3)
  have h4' : abc = aV (mV a b) ac := (aIff (mVN ha hb) (hac ▸ mVN ha hc)).mp ((efA _ _ _ _).mp h4)
  rw [← hbc, ← h3', h4', hac]
private theorem two_mulV_eq_addV {a : V} (ha : NO E a) :
    mV (nV 2) a = aV a a := by
  let body : Formula := .ex (.and (fMul 2 1 0) (fAdd 1 1 0))
  have h := omInd 1 body ⟨bfM (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩
    (fun _ => (nV 2 : V))
    (fun z hz => ⟨z, (efM _ _ _ _).mpr (muZ (nVN 2) hz),
      (efA _ _ _ _).mpr (adZ (nZer hz) hz)⟩)
    (fun x x' hx hxx' ⟨m, hm, ha2⟩ => by
      have hx' := suU hxx' (sVS x); subst hx'
      have hm0 : Mul E (nV 2) x m := (efM _ _ _ _).mp hm
      have ha0 : Add E x x m := (efA _ _ _ _).mp ha2
      have hm' : m = mV (nV 2) x := (mIff (nVN 2) hx).mp hm0
      have ha' : m = aV x x := (aIff hx hx).mp ha0
      refine ⟨sV (sV m), (efM _ _ _ _).mpr ?_, (efA _ _ _ _).mpr ?_⟩
      · dsimp only [pushValue]
        have h2m : Add E m (nV 2) (sV (sV m)) := by
          have h0 := adZ (hm' ▸ mVN (nVN 2) hx) (zE)
          have h1 := adS h0 (sVS _) (sVS _)
          exact adS h1 (sVS _) (sVS _)
        exact muS hm0 hxx' h2m
      · dsimp only [pushValue]
        have hs1 := saV hx x hx
        have hs2 := aVs (sVN hx) hx
        rw [hs1, ← ha'] at hs2
        rw [← hs2]; exact aVS (sVN hx) (sVN hx))
  obtain ⟨m, hm, ha2⟩ := h a ha
  exact ((mIff (nVN 2) ha).mp ((efM _ _ _ _).mp hm)).symm.trans
    ((aIff ha ha).mp ((efA _ _ _ _).mp ha2))
private theorem two_mulV_lt {a b : V}
    (ha : NO E a) (hb : NO E b) (hlt : E a b) :
    E (mV (nV 2) a) (mV (nV 2) b) := by
  rw [two_mulV_eq_addV ha, two_mulV_eq_addV hb]
  have h1 := addV_lt_addV_left ha b hb a ha hlt
  have h2 := addV_lt_addV_left hb b hb a ha hlt
  rw [aVc hb a ha] at h2
  exact nat_lt_trans _ (aVN hb hb) _ _ h1 h2
private theorem tmInj {a b : V}
    (ha : NO E a) (hb : NO E b)
    (heq : mV (nV 2) a = mV (nV 2) b) : a = b := by
  rcases nTri a ha b hb with hlt | rfl | hgt
  · exact False.elim (mem_irrefl _ (heq ▸ two_mulV_lt ha hb hlt))
  · rfl
  · exact False.elim (mem_irrefl _ (heq ▸ two_mulV_lt hb ha hgt))
private theorem succ_mulV {s : V} (hs : NO E s) :
    ∀ x, NO E x → mV (sV s) x = aV (mV s x) x := by
  have hs1Nat := sVN hs
  let b2 : Formula := .ex (.ex (.and (fMul 3 2 1) (.and (fAdd 1 2 0) (fMul 4 2 0))))
  let e2 : Nat → V := fun i => if i = 0 then s else sV s
  have hm2 := omInd 2 b2
    ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩ e2
    (fun z hz =>
      ⟨z, z, (efM _ _ _ _).mpr (muZ hs hz),
        (efA _ _ _ _).mpr (adZ (nZer hz) hz),
        (efM _ _ _ _).mpr (muZ hs1Nat hz)⟩)
    (fun x x' hx hxx' ⟨sx, s1x, hm1, ha1, hm2⟩ => by
      have hx' := suU hxx' (sVS x); subst hx'
      have hm10 : Mul E s x sx := (efM _ _ _ _).mp hm1
      have ha10 : Add E sx x s1x := (efA _ _ _ _).mp ha1
      have hm20 : Mul E (sV s) x s1x := (efM _ _ _ _).mp hm2
      have hsx : sx = mV s x := (mIff hs hx).mp hm10
      have hs1x : s1x = aV sx x := (aIff (hsx ▸ mVN hs hx) hx).mp ha10
      have hm2' : s1x = mV (sV s) x := (mIff hs1Nat hx).mp hm20
      refine ⟨aV sx s, aV s1x (sV s),
        (efM _ _ _ _).mpr (muS hm10 hxx' (aVS (hsx ▸ mVN hs hx) hs)),
        (efA _ _ _ _).mpr ?_,
        (efM _ _ _ _).mpr (muS hm20 hxx' (aVS (hm2' ▸ mVN hs1Nat hx) hs1Nat))⟩
      dsimp only [pushValue, e2]
      have hsxNat : NO E sx := hsx ▸ mVN hs hx
      have hgoal : aV s1x (sV s) = aV (aV sx s) (sV x) := by
        rw [hs1x, aVs (aVN hsxNat hx) hs,
          aVs (aVN hsxNat hs) hx,
          aVa hsxNat hx s hs, aVa hsxNat hs x hx,
          aVc hx s hs]
      rw [hgoal]; exact aVS (aVN hsxNat hs) (sVN hx))
  intro x hx
  obtain ⟨sx, s1x, hm1, ha1, hm2⟩ := hm2 x hx
  have hsx : sx = mV s x := (mIff hs hx).mp ((efM _ _ _ _).mp hm1)
  have hs1x : s1x = aV sx x := (aIff (hsx ▸ mVN hs hx) hx).mp ((efA _ _ _ _).mp ha1)
  have hm2' : s1x = mV (sV s) x := (mIff hs1Nat hx).mp ((efM _ _ _ _).mp hm2)
  rw [← hm2', hs1x, hsx]
private theorem tri_succ_mulV {s : V} (hs : NO E s) :
    mV (sV s) (sV (sV s)) =
      aV (mV s (sV s)) (mV (nV 2) (sV s)) := by
  have hs1 := sVN hs
  rw [two_mulV_eq_addV hs1, mVs hs1 hs1,
    succ_mulV hs (sV s) hs1,
    aVa (mVN hs hs1) hs1 (sV s) hs1]
private theorem triH :
    ∀ s, NO E s → ∃ q, NO E q ∧
      mV (nV 2) q = mV s (sV s) := by
  let body : Formula := .ex (.ex (.ex (.and (fNatObject 2) (.and (fSucc 3 1) (.and (fMul 4 2 0) (fMul 3 1 0))))))
  have h := omInd 1 body
    ⟨bfNO (by omega), ⟨bfS (by omega) (by omega),
      ⟨bfM (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩⟩
    (fun _ => (nV 2 : V))
    (fun z hz => by
      have hzeq : z = zV := emU hz (zE)
      have hz0 : mV (zV : V) (sV (zV : V)) = zV := by
        rw [mVs (zN) (zN),
          mVz (zN), aVz (zN)]
      refine ⟨zV, sV (zV), zV,
        (efNO _ _).mpr (zN),
        (efS _ _ _).mpr (by dsimp only [pushValue]; rw [hzeq]; exact sVS _),
        (efM _ _ _ _).mpr (muZ (nVN 2) (zE)),
        (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]; rw [hzeq]
      have hspec : Mul E zV (sV zV) (mV zV (sV zV)) := mVS (zN) (sVN (zN))
      rwa [hz0] at hspec)
    (fun s s' hs hss' ⟨q, s1, p, hq, hs1, h2q, hsp⟩ => by
      have hs'eq := suU hss' (sVS s); subst hs'eq
      have hs1eq := suU ((efS _ _ _).mp hs1) (sVS s); subst hs1eq
      have hqNat : NO E q := (efNO _ _).mp hq
      have h2q' : p = mV (nV 2) q := (mIff (nVN 2) hqNat).mp ((efM _ _ _ _).mp h2q)
      have hsp' : p = mV s (sV s) := (mIff hs (sVN hs)).mp ((efM _ _ _ _).mp hsp)
      have hs1Nat := sVN hs
      have hq'Nat := aVN hqNat hs1Nat
      have hcalc : mV (nV 2) (aV q (sV s)) =
          mV (sV s) (sV (sV s)) := by
        rw [aVLd (nVN 2) hqNat (sV s) hs1Nat,
          ← h2q', hsp', ← tri_succ_mulV hs]
      refine ⟨aV q (sV s), sV (sV s),
        mV (nV 2) (aV q (sV s)),
        (efNO _ _).mpr hq'Nat, (efS _ _ _).mpr (sVS _),
        (efM _ _ _ _).mpr (mVS (nVN 2) hq'Nat),
        (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]
      rw [hcalc]; exact mVS hs1Nat (sVN hs1Nat))
  intro s hs
  obtain ⟨q, s1, p, hq, hs1, h2q, hsp⟩ := h s hs
  have hs1eq := suU ((efS _ _ _).mp hs1) (sVS s); subst hs1eq
  have hqNat : NO E q := (efNO _ _).mp hq
  exact ⟨q, hqNat, ((mIff (nVN 2) hqNat).mp ((efM _ _ _ _).mp h2q)).symm.trans
    ((mIff hs (sVN hs)).mp ((efM _ _ _ _).mp hsp))⟩
private theorem cEqF {a b p : V}
    (hc : Cantor E a b p) :
    mV (nV 2) p =
      aV (mV (aV a b) (sV (aV a b)))
        (mV (nV 2) b) := by
  rcases hc with ⟨ha, hb, hp, two, sum, next, prod, tb, tz, tot, h2, hadd, hs, hm1, hm2, hm3, ha2, heq⟩
  have := nmU h2 (nVnm 2); subst this
  have := (aIff ha hb).mp hadd; subst this
  have := suU hs (sVS _); subst this
  have := (mIff (aVN ha hb) (sVN (aVN ha hb))).mp hm1; subst this
  have := (mIff (nVN 2) hb).mp hm2; subst this
  have := (aIff (mVN (aVN ha hb) (sVN (aVN ha hb)))
    (mVN (nVN 2) hb)).mp ha2; subst this
  exact ((mIff (nVN 2) hp).mp hm3).symm.trans heq
private theorem cantor_of_formula {a b p : V}
    (ha : NO E a) (hb : NO E b) (hp : NO E p)
    (heq : mV (nV 2) p =
      aV (mV (aV a b) (sV (aV a b)))
        (mV (nV 2) b)) : Cantor E a b p :=
  let s := aV a b
  have hs := aVN ha hb
  ⟨ha, hb, hp, nV 2, s, sV s,
    mV s (sV s), mV (nV 2) b,
    mV (nV 2) p,
    aV (mV s (sV s)) (mV (nV 2) b),
    nVnm 2, aVS ha hb, sVS s,
    mVS hs (sVN hs), mVS (nVN 2) hb,
    mVS (nVN 2) hp,
    aVS (mVN hs (sVN hs)) (mVN (nVN 2) hb),
    heq⟩
private theorem cEx {a b : V}
    (ha : NO E a) (hb : NO E b) : ∃ p, Cantor E a b p := by
  let s := aV a b
  have hs := aVN ha hb
  obtain ⟨q, hq, h2q⟩ := triH s hs
  let p := aV q b
  have hp := aVN hq hb
  refine ⟨p, cantor_of_formula ha hb hp ?_⟩
  rw [aVLd (nVN 2) hq b hb, h2q]
private theorem cUnq {a b p₁ p₂ : V}
    (h1 : Cantor E a b p₁) (h2 : Cantor E a b p₂) : p₁ = p₂ :=
  tmInj h1.2.2.1 h2.2.2.1 ((cEqF h1).trans (cEqF h2).symm)
private theorem nV_lt : ∀ a b : Nat, a < b → E (nV a : V) (nV b)
  | a, 0, h => by omega
  | a, b + 1, h => by
    have hsb : Succ E (nV b : V) (nV (b + 1)) := sVS (nV b)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact (hsb (nV a)).mpr (Or.inl (nV_lt a b hlt))
    · exact (hsb (nV a)).mpr (Or.inr rfl)
private theorem nV_inj {a b : Nat} (h : (nV a : V) = nV b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (mem_irrefl (nV b : V) (h ▸ (nV_lt a b hlt : E (nV a) (nV b))))
  · exact heq
  · exact False.elim (mem_irrefl (nV a : V) (h.symm ▸ (nV_lt b a hgt : E (nV b) (nV a))))
private theorem terminal_of_ge_207 {q : Nat} (hq : 207 ≤ q) (l r : V) :
    Terminal E ⟨nV q, l, r⟩ := by
  intro i hi
  have heq : (nV i.val : V) = nV q := nmU (nVnm i.val) hi
  have := nV_inj heq
  omega
private theorem mulV_one {a : V} (ha : NO E a) : mV a (nV 1) = a := by
  show mV a (sV (zV : V)) = a
  rw [mVs ha (zN), mVz ha, zaV a ha]
private theorem zero_mulV : ∀ x, NO E x → mV (zV : V) x = zV := by
  let body : Formula := fMul 1 0 1
  have h := omInd 1 body (bfM (by omega) (by omega) (by omega)) (fun _ => (zV : V))
    (fun z hz => by
      have hze := emU hz zE; subst hze
      exact (efM _ _ _ _).mpr (muZ zN zE))
    (fun x x' hx hxx' ih => by
      have hx' := suU hxx' (sVS x); subst hx'
      have ih' : mV (zV : V) x = zV := ((mIff zN hx).mp ((efM _ _ _ _).mp ih)).symm
      apply (efM _ _ _ _).mpr
      dsimp only [pushValue]
      have hs := mVS (zN : NO E (zV : V)) (sVN hx)
      rwa [mVs zN hx, ih', aVz zN] at hs)
  intro x hx
  exact ((mIff zN hx).mp ((efM _ _ _ _).mp (h x hx))).symm
private theorem mVc {a b : V} (ha : NO E a) (hb : NO E b) : mV a b = mV b a := by
  let body : Formula := .ex (.and (fMul 2 1 0) (fMul 1 2 0))
  have h := omInd 1 body ⟨bfM (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩ (fun _ => a)
    (fun z hz => by
      have hzeq := emU hz zE; subst hzeq
      refine ⟨zV, (efM _ _ _ _).mpr (muZ ha zE), (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]; have hs := mVS (zN : NO E (zV : V)) ha; rwa [zero_mulV a ha] at hs)
    (fun x x' hx hxx' ⟨p, h1, h2⟩ => by
      have hx' := suU hxx' (sVS x); subst hx'
      have h1e : p = mV a x := (mIff ha hx).mp ((efM _ _ _ _).mp h1)
      have h2e : p = mV x a := (mIff hx ha).mp ((efM _ _ _ _).mp h2)
      refine ⟨aV p a, (efM _ _ _ _).mpr ?_, (efM _ _ _ _).mpr ?_⟩
      · dsimp only [pushValue]; rw [h1e, ← mVs ha hx]; exact mVS ha (sVN hx)
      · dsimp only [pushValue]; rw [h2e, ← succ_mulV hx a ha]; exact mVS (sVN hx) ha)
  obtain ⟨p, h1, h2⟩ := h b hb
  exact ((mIff ha hb).mp ((efM _ _ _ _).mp h1)).symm.trans ((mIff hb ha).mp ((efM _ _ _ _).mp h2))
private theorem mVa {a b c : V} (ha : NO E a) (hb : NO E b) (hc : NO E c) :
    mV (mV a b) c = mV a (mV b c) := by
  let body : Formula := .ex (.ex (.and (fMul 4 2 1) (.and (fMul 3 1 0) (fMul 5 2 0))))
  let env : Nat → V := fun i => if i = 0 then a else if i = 1 then b else mV a b
  have h := omInd 3 body
    ⟨bfM (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩ env
    (fun z hz => by
      have hze := emU hz zE; subst hze
      exact ⟨zV, zV, (efM _ _ _ _).mpr (muZ hb zE), (efM _ _ _ _).mpr (muZ ha zE), (efM _ _ _ _).mpr (muZ (mVN ha hb) zE)⟩)
    (fun c c' hc hcc' ⟨bc, abc, h1, h2, h3⟩ => by
      have hc' := suU hcc' (sVS c); subst hc'
      have hbc : bc = mV b c := (mIff hb hc).mp ((efM _ _ _ _).mp h1)
      subst hbc
      have habc1 : abc = mV a (mV b c) := (mIff ha (mVN hb hc)).mp ((efM _ _ _ _).mp h2)
      have habc2 : abc = mV (mV a b) c := (mIff (mVN ha hb) hc).mp ((efM _ _ _ _).mp h3)
      refine ⟨aV (mV b c) b, aV abc (mV a b),
        (efM _ _ _ _).mpr (by dsimp only [pushValue, env]; rw [← mVs hb hc]; exact mVS hb (sVN hc)),
        (efM _ _ _ _).mpr (by
          dsimp only [pushValue, env]
          rw [habc1, ← aVLd ha (mVN hb hc) b hb]; exact mVS ha (aVN (mVN hb hc) hb)),
        (efM _ _ _ _).mpr (by
          dsimp only [pushValue, env]
          rw [habc2, ← mVs (mVN ha hb) hc]; exact mVS (mVN ha hb) (sVN hc))⟩)
  obtain ⟨bc, abc, h1, h2, h3⟩ := h c hc
  have hbc : bc = mV b c := (mIff hb hc).mp ((efM _ _ _ _).mp h1)
  subst hbc
  exact ((mIff (mVN ha hb) hc).mp ((efM _ _ _ _).mp h3)).symm.trans ((mIff ha (mVN hb hc)).mp ((efM _ _ _ _).mp h2))
private theorem one_mulV {a : V} (ha : NO E a) : mV (nV 1) a = a := by
  rw [mVc (nVN 1) ha, mulV_one ha]
private theorem mulV_numV (a : Nat) : ∀ b, mV (nV a : V) (nV b : V) = nV (a * b)
  | 0 => by simp only [Nat.mul_zero]; exact mVz (nVN a)
  | b + 1 => by
    show mV (nV a : V) (sV (nV b : V)) = nV (a * (b + 1))
    rw [mVs (nVN a) (nVN b), mulV_numV a b, addV_numV, Nat.mul_succ]
private theorem addV_cancel_right {a b c : V} (ha : NO E a) (hb : NO E b) (hc : NO E c)
    (h : aV a c = aV b c) : a = b := by
  rw [aVc ha c hc, aVc hb c hc] at h
  exact addV_cancel_left hc ha hb h
private theorem internalReach_trans {c1 c2 c3 : V}
    (h12 : InternalReach E c1 c2) (h23 : InternalReach E c2 c3) : InternalReach E c1 c3 :=
  (internal_startup_and_linkedHalts V E hZFC.ne hZFC.m).2.1 c1 c2 c3 h12 h23
private theorem internalReach_refl {c : V} (hc : NO E c) : InternalReach E c c :=
  hZFC.sb.2.2.2.2.2.2.2.2.2.2.1 c hc
private theorem internalReach_one {c1 c2 : V} (hs : NumericStep E c1 c2) : InternalReach E c1 c2 :=
  hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 hs
private theorem pow2_exists : ∀ n, NO E n → ∃ p, Pow2 E n p := hZFC.sb.1
private theorem pow2_unique : ∀ {n p₁ p₂ : V}, Pow2 E n p₁ → Pow2 E n p₂ → p₁ = p₂ :=
  fun {_ _ _} => hZFC.sb.2.1 _ _ _
private theorem pow2_zero : Pow2 E (zV : V) (nV 1) := hZFC.sb.2.2.1 zV (nV 1) zE (nVnm 1)
private theorem pow2_succ {n p : V} (hp : Pow2 E n p) : Pow2 E (sV n) (mV (nV 2) p) :=
  hZFC.sb.2.2.2.1 n p (sV n) (nV 2) (mV (nV 2) p) hp (sVS n) (nVnm 2) (mVS (nVN 2) hp.2.1)
open Classical in
private noncomputable def p2V (n : V) : V := if h : NO E n then Classical.choose (pow2_exists n h) else nV 1
private theorem p2VS {n : V} (hn : NO E n) : Pow2 E n (p2V n) := by
  classical
  unfold p2V; rw [dif_pos hn]; exact Classical.choose_spec (pow2_exists n hn)
private theorem p2VN {n : V} (hn : NO E n) : NO E (p2V n) := (p2VS hn).2.1
private theorem p2V_iff {n p : V} (hn : NO E n) : Pow2 E n p ↔ p = p2V n :=
  ⟨fun h => pow2_unique h (p2VS hn), fun h => h ▸ p2VS hn⟩
private theorem p2V_zero : p2V (zV : V) = nV 1 := pow2_unique (p2VS zN) pow2_zero
private theorem p2V_succ {n : V} (hn : NO E n) : p2V (sV n) = mV (nV 2) (p2V n) :=
  pow2_unique (p2VS (sVN hn)) (pow2_succ (p2VS hn))
private theorem p2V_add {a : V} (ha : NO E a) : ∀ b, NO E b → p2V (aV a b) = mV (p2V a) (p2V b) :=
  fun b hb => pow2_unique (p2VS (aVN ha hb))
    (hZFC.sb.2.2.2.2.1 a b (aV a b) (p2V a) (p2V b) (mV (p2V a) (p2V b)) (p2VS ha) (p2VS hb) (aVS ha hb) (mVS (p2VN ha) (p2VN hb)))
private theorem p2V_num : ∀ k : Nat, p2V (nV k : V) = nV (2 ^ k)
  | 0 => p2V_zero
  | k + 1 => by show p2V (sV (nV k : V)) = nV (2 ^ (k + 1)); rw [p2V_succ (nVN k), p2V_num k, mulV_numV, Nat.pow_succ, Nat.mul_comm]
private theorem p2V_pos : ∀ n, NO E n → ¬ Empty E (p2V n) := fun n hn => hZFC.sb.2.2.2.2.2.1 n (p2V n) (p2VS hn)
private theorem ones_exists {n : V} (hn : NO E n) : ∃ o, Ones E n o := by
  rcases nCas (p2V n) (p2VN hn) with hz | ⟨o, hoN, hos⟩
  · exact False.elim (p2V_pos n hn hz)
  · exact ⟨o, hn, hoN, p2V n, nV 1, p2VS hn, nVnm 1, adS (adZ hoN zE) (sVS (zV : V)) hos⟩
private theorem ones_unique {n o₁ o₂ : V} (h1 : Ones E n o₁) (h2 : Ones E n o₂) : o₁ = o₂ := by
  rcases h1 with ⟨hn, ho1, p1, one1, hp1, hone1, ha1⟩
  rcases h2 with ⟨_, ho2, p2, one2, hp2, hone2, ha2⟩
  have := pow2_unique hp1 hp2; subst this
  have := nmU hone1 hone2; subst this
  exact addV_cancel_right ho1 ho2 (nVN 1)
    (((aIff ho1 (nVN 1)).mp (nmU hone1 (nVnm 1) ▸ ha1)).symm.trans ((aIff ho2 (nVN 1)).mp (nmU hone1 (nVnm 1) ▸ ha2)))
open Classical in
private noncomputable def oV (n : V) : V := if h : NO E n then Classical.choose (ones_exists h) else zV
private theorem oVS {n : V} (hn : NO E n) : Ones E n (oV n) := by
  classical
  unfold oV; rw [dif_pos hn]; exact Classical.choose_spec (ones_exists hn)
private theorem oVN {n : V} (hn : NO E n) : NO E (oV n) := (oVS hn).2.1
private theorem oV_iff {n o : V} (hn : NO E n) : Ones E n o ↔ o = oV n :=
  ⟨fun h => ones_unique h (oVS hn), fun h => h ▸ oVS hn⟩
private theorem oV_add_one {n : V} (hn : NO E n) : aV (oV n) (nV 1) = p2V n := by
  rcases oVS hn with ⟨_, hoN, p, one, hp, hone, ha⟩
  have := (p2V_iff hn).mp hp; subst this
  have := nmU hone (nVnm 1); subst this
  exact ((aIff hoN (nVN 1)).mp ha).symm
private theorem oV_of_add_one {n o : V} (hn : NO E n) (ho : NO E o) (h : aV o (nV 1) = p2V n) :
    o = oV n :=
  addV_cancel_right ho (oVN hn) (nVN 1) (h.trans (oV_add_one hn).symm)
private theorem oV_zero : oV (zV : V) = zV :=
  (oV_of_add_one zN zN (by rw [zaV (nV 1) (nVN 1), p2V_zero])).symm
private theorem oV_succ {n : V} (hn : NO E n) : oV (sV n) = aV (nV 1) (mV (nV 2) (oV n)) := by
  symm; apply oV_of_add_one (sVN hn) (aVN (nVN 1) (mVN (nVN 2) (oVN hn)))
  rw [aVc (nVN 1) _ (mVN (nVN 2) (oVN hn)), aVa (mVN (nVN 2) (oVN hn)) (nVN 1) (nV 1) (nVN 1),
    addV_numV 1 1]
  rw [show aV (mV (nV 2) (oV n)) (nV 2) = aV (mV (nV 2) (oV n)) (mV (nV 2) (nV 1)) by rw [mulV_one (nVN 2)],
    ← aVLd (nVN 2) (oVN hn) (nV 1) (nVN 1), oV_add_one hn, p2V_succ hn]
private theorem oV_add_p2V {n : V} (hn : NO E n) : aV (oV n) (p2V n) = oV (sV n) := by
  apply oV_of_add_one (sVN hn) (aVN (oVN hn) (p2VN hn))
  rw [aVc (oVN hn) (p2V n) (p2VN hn), aVa (p2VN hn) (oVN hn) (nV 1) (nVN 1),
    oV_add_one hn, ← two_mulV_eq_addV (p2VN hn), p2V_succ hn]
private theorem oV_succ_mul {n x : V} (hn : NO E n) (hx : NO E x) :
    aV (nV 1) (mV (nV 2) (aV (oV n) (mV (p2V n) x))) = aV (oV (sV n)) (mV (p2V (sV n)) x) := by
  rw [aVLd (nVN 2) (oVN hn) _ (mVN (p2VN hn) hx),
    ← aVa (nVN 1) (mVN (nVN 2) (oVN hn)) _ (mVN (nVN 2) (mVN (p2VN hn) hx)),
    ← oV_succ hn, ← mVa (nVN 2) (p2VN hn) hx, ← p2V_succ hn]
private theorem oV_shift_left {n x : V} (hn : NO E n) (hx : NO E x) :
    aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) x))) = aV (oV (sV n)) (mV (p2V (sV n)) x) := by
  rw [aVLd (p2VN hn) (nVN 1) _ (mVN (nVN 2) hx), mulV_one (p2VN hn),
    ← aVa (oVN hn) (p2VN hn) _ (mVN (p2VN hn) (mVN (nVN 2) hx)), oV_add_p2V hn,
    ← mVa (p2VN hn) (nVN 2) hx, mVc (p2VN hn) (nVN 2), ← p2V_succ hn]
private theorem oV_add {a b x : V} (ha : NO E a) (hb : NO E b) (hx : NO E x) :
    aV (oV a) (mV (p2V a) (aV (oV b) (mV (p2V b) x))) = aV (oV (aV a b)) (mV (p2V (aV a b)) x) := by
  have h1 : aV (oV a) (mV (p2V a) (oV b)) = oV (aV a b) := by
    apply oV_of_add_one (aVN ha hb) (aVN (oVN ha) (mVN (p2VN ha) (oVN hb)))
    rw [aVc (oVN ha) _ (mVN (p2VN ha) (oVN hb)), aVa (mVN (p2VN ha) (oVN hb)) (oVN ha) (nV 1) (nVN 1),
      oV_add_one ha]
    rw [show aV (mV (p2V a) (oV b)) (p2V a) = aV (mV (p2V a) (oV b)) (mV (p2V a) (nV 1)) by rw [mulV_one (p2VN ha)],
      ← aVLd (p2VN ha) (oVN hb) (nV 1) (nVN 1), oV_add_one hb, ← p2V_add ha b hb]
  rw [aVLd (p2VN ha) (oVN hb) _ (mVN (p2VN hb) hx),
    ← aVa (oVN ha) (mVN (p2VN ha) (oVN hb)) _ (mVN (p2VN ha) (mVN (p2VN hb) hx)),
    h1, ← mVa (p2VN ha) (p2VN hb) hx, ← p2V_add ha b hb]
private theorem oV_num : ∀ k : Nat, oV (nV k : V) = nV (2 ^ k - 1)
  | 0 => oV_zero
  | k + 1 => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    show oV (sV (nV k : V)) = nV (2 ^ (k + 1) - 1)
    rw [oV_succ (nVN k), oV_num k, mulV_numV, addV_numV]
    congr 1; rw [Nat.pow_succ]; omega
private theorem tailBitsV_exists : ∀ t, NO E t → ∃ r, TailBitsV E t r := hZFC.sb.2.2.2.2.2.2.1
private theorem tailBitsV_unique {t r₁ r₂ : V} (h1 : TailBitsV E t r₁) (h2 : TailBitsV E t r₂) : r₁ = r₂ :=
  hZFC.sb.2.2.2.2.2.2.2.1 t r₁ r₂ h1 h2
private theorem tailBitsV_zero : TailBitsV E (zV : V) (zV : V) := hZFC.sb.2.2.2.2.2.2.2.2.1 zV zE
private theorem tailBitsV_succ {t r : V} (ht : TailBitsV E t r) : TailBitsV E (sV t) (aV (nV 6) (mV (nV 8) r)) :=
  hZFC.sb.2.2.2.2.2.2.2.2.2.1 t r (sV t) (nV 6) (nV 8) (mV (nV 8) r) (aV (nV 6) (mV (nV 8) r))
    ht (sVS t) (nVnm 6) (nVnm 8) (mVS (nVN 8) ht.2.1) (aVS (nVN 6) (mVN (nVN 8) ht.2.1))
open Classical in
private noncomputable def tBV (t : V) : V := if h : NO E t then Classical.choose (tailBitsV_exists t h) else zV
private theorem tBVS {t : V} (ht : NO E t) : TailBitsV E t (tBV t) := by
  classical
  unfold tBV; rw [dif_pos ht]; exact Classical.choose_spec (tailBitsV_exists t ht)
private theorem tBVN {t : V} (ht : NO E t) : NO E (tBV t) := (tBVS ht).2.1
private theorem tBV_iff {t r : V} (ht : NO E t) : TailBitsV E t r ↔ r = tBV t :=
  ⟨fun h => tailBitsV_unique h (tBVS ht), fun h => h ▸ tBVS ht⟩
private theorem tBV_zero : tBV (zV : V) = zV := tailBitsV_unique (tBVS zN) tailBitsV_zero
private theorem tBV_succ {t : V} (ht : NO E t) : tBV (sV t) = aV (nV 6) (mV (nV 8) (tBV t)) :=
  tailBitsV_unique (tBVS (sVN ht)) (tailBitsV_succ (tBVS ht))
private noncomputable def rBlkV (v suf : V) : V :=
  mV (nV 2) (aV (oV (sV v)) (mV (p2V (sV v)) suf))
private theorem rBlkV_nat {v suf : V} (hv : NO E v) (hs : NO E suf) : NO E (rBlkV v suf) :=
  mVN (nVN 2) (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs))
private theorem rBlkV_spec {v suf : V} (hv : NO E v) (hs : NO E suf) : RegBlockV E v suf (rBlkV v suf) :=
  ⟨hv, hs, rBlkV_nat hv hs, sV v, oV (sV v), p2V (sV v), nV 2, mV (p2V (sV v)) suf,
    aV (oV (sV v)) (mV (p2V (sV v)) suf), sVS v, oVS (sVN hv), p2VS (sVN hv), nVnm 2,
    mVS (p2VN (sVN hv)) hs, aVS (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs),
    mVS (nVN 2) (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs))⟩
private theorem rBlkV_unique {v suf r : V} (h : RegBlockV E v suf r) : r = rBlkV v suf := by
  rcases h with ⟨hv, hs, _, vs, o, p, two, prod, sum, hvs, ho, hp, h2, hm1, ha, hm2⟩
  have := suU hvs (sVS v); subst this
  have := (oV_iff (sVN hv)).mp ho; subst this
  have := (p2V_iff (sVN hv)).mp hp; subst this
  have := nmU h2 (nVnm 2); subst this
  have := (mIff (p2VN (sVN hv)) hs).mp hm1; subst this
  have := (aIff (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs)).mp ha; subst this
  exact (mIff (nVN 2) (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs))).mp hm2
private theorem tBV_succ_eq_rBlk {t : V} (ht : NO E t) : tBV (sV t) = rBlkV (nV 1) (tBV t) := by
  unfold rBlkV
  have ho2 : oV (sV (nV 1 : V)) = nV 3 := oV_num 2
  have hp2 : p2V (sV (nV 1 : V)) = nV 4 := p2V_num 2
  rw [tBV_succ ht, ho2, hp2, aVLd (nVN 2) (nVN 3) _ (mVN (nVN 4) (tBVN ht)),
    mulV_numV 2 3, ← mVa (nVN 2) (nVN 4) (tBVN ht), mulV_numV 2 4]
private theorem numericConfCode_exists {q l r : V} (hq : NO E q) (hl : NO E l) (hr : NO E r) :
    ∃ c, NumericConfCode E ⟨q, l, r⟩ c := by
  obtain ⟨lr, hlr⟩ := cEx hl hr
  obtain ⟨c, hc⟩ := cEx hq hlr.2.2.1
  exact ⟨c, lr, hlr, hc⟩
private theorem numericConfCode_unique {s : Conf V} {c₁ c₂ : V}
    (h1 : NumericConfCode E s c₁) (h2 : NumericConfCode E s c₂) : c₁ = c₂ := by
  rcases h1 with ⟨lr1, ha1, hb1⟩
  rcases h2 with ⟨lr2, ha2, hb2⟩
  have := cUnq ha1 ha2; subst this
  exact cUnq hb1 hb2
private theorem numericConfCode_nat {s : Conf V} {c : V} (h : NumericConfCode E s c) :
    NO E s.q ∧ NO E s.left ∧ NO E s.right ∧ NO E c := by
  rcases h with ⟨lr, h1, h2⟩
  exact ⟨h2.1, h1.1, h1.2.1, h2.2.2.1⟩
private def SafeReachV (q : Nat) (l r : V) (q' : Nat) (l' r' : V) : Prop :=
  NO E l → NO E r →
  ∀ c, NumericConfCode E ⟨nV q, l, r⟩ c →
    ∃ c', NumericConfCode E ⟨nV q', l', r'⟩ c' ∧ InternalReach E c c'
private theorem SafeReachV.refl (q : Nat) (l r : V) : SafeReachV q l r q l r :=
  fun _ _ c hc => ⟨c, hc, internalReach_refl (numericConfCode_nat hc).2.2.2⟩
private theorem SafeReachV.trans {q1 q2 q3 : Nat} {l1 r1 l2 r2 l3 r3 : V}
    (h12 : SafeReachV q1 l1 r1 q2 l2 r2) (h23 : SafeReachV q2 l2 r2 q3 l3 r3) :
    SafeReachV q1 l1 r1 q3 l3 r3 := by
  intro hl1 hr1 c1 hc1
  obtain ⟨c2, hc2, hr12⟩ := h12 hl1 hr1 c1 hc1
  have hn2 := numericConfCode_nat hc2
  obtain ⟨c3, hc3, hr23⟩ := h23 hn2.2.1 hn2.2.2.1 c2 hc2
  exact ⟨c3, hc3, internalReach_trans hr12 hr23⟩
private def beqOptTrans : Option (Bool × Bool × Nat) → Option (Bool × Bool × Nat) → Bool
  | none, none => true
  | some (w1, d1, n1), some (w2, d2, n2) => w1 == w2 && d1 == d2 && Nat.beq n1 n2
  | _, _ => false
private theorem beqOptTrans_sound : ∀ a b, beqOptTrans a b = true → a = b
  | none, none, _ => rfl
  | none, some _, h => by simp [beqOptTrans] at h
  | some _, none, h => by simp [beqOptTrans] at h
  | some (w1, d1, n1), some (w2, d2, n2), h => by
    simp only [beqOptTrans, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hn⟩
    rw [Nat.eq_of_beq_eq_true hn]
private def allRowsMatch : Nat → Bool
  | 0 => true
  | n + 1 =>
    let a := fastRow n
    let b := literalRows.getD n (none, none)
    beqOptTrans a.1 b.1 && beqOptTrans a.2 b.2 && allRowsMatch n
private theorem allRowsMatch_ok : allRowsMatch 207 = true := by decide
private theorem allRowsMatch_sound : ∀ n, allRowsMatch n = true →
    ∀ q, q < n → fastRow q = literalRows.getD q (none, none)
  | 0, _, _, hq => by omega
  | n + 1, h, q, hq => by
    unfold allRowsMatch at h; dsimp only at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h12, hrest⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
    · exact allRowsMatch_sound n hrest q hlt
    · exact Prod.ext (beqOptTrans_sound _ _ h1) (beqOptTrans_sound _ _ h2)
private theorem fastRow_eq_literal {q : Nat} (hq : q < 207) :
    fastRow q = literalRows.getD q (none, none) :=
  allRowsMatch_sound 207 allRowsMatch_ok q hq
private noncomputable def bitVal (b : Bool) (x : V) : V :=
  if b then aV (nV 1) (mV (nV 2) x) else mV (nV 2) x
private theorem bvT (x : V) : bitVal true x = aV (nV 1) (mV (nV 2) x) := rfl
private theorem bvF (x : V) : bitVal false x = mV (nV 2) x := rfl
private theorem bitVal_nat (b : Bool) {x : V} (hx : NO E x) : NO E (bitVal b x) := by
  cases b with
  | false => exact mVN (nVN 2) hx
  | true => exact aVN (nVN 1) (mVN (nVN 2) hx)
private theorem bitVal_spec (b : Bool) {x : V} (hx : NO E x) : BitCons E b x (bitVal b x) := by
  cases b with
  | false =>
    refine ⟨zV, nV 2, mV (nV 2) x, zE, nVnm 2, mVS (nVN 2) hx, ?_⟩
    have := aVS zN (mVN (nVN 2) hx)
    rwa [zaV _ (mVN (nVN 2) hx)] at this
  | true =>
    exact ⟨nV 1, nV 2, mV (nV 2) x, nVnm 1, nVnm 2, mVS (nVN 2) hx, aVS (nVN 1) (mVN (nVN 2) hx)⟩
private theorem step_one_R {q next : Nat} {read w : Bool} (hq : q < 207)
    (hrow : (if read then (fastRow q).2 else (fastRow q).1) = some (w, true, next))
    (left suf : V) (hsuf : NO E suf) :
    SafeReachV q left (bitVal read suf) next (bitVal w left) suf := by
  intro hl hr c hc
  obtain ⟨c', hc'⟩ := numericConfCode_exists (nVN next) (bitVal_nat w hl) hsuf
  have hstep : NumericStep E c c' := by
    refine ⟨⟨nV q, left, bitVal read suf⟩, ⟨nV next, bitVal w left, suf⟩, hc, hc',
      ⟨nVN q, hl, hr⟩, ⟨nVN next, bitVal_nat w hl, hsuf⟩, ⟨q, hq⟩, nVnm q,
      read, w, true, next, ?_, suf, bitVal_spec read hsuf, nVnm next, bitVal_spec w hl, rfl⟩
    rw [← fastRow_eq_literal hq]; exact hrow
  exact ⟨c', hc', internalReach_one hstep⟩
private theorem step_one_L {q next : Nat} {read w b : Bool} (hq : q < 207)
    (hrow : (if read then (fastRow q).2 else (fastRow q).1) = some (w, false, next))
    (l' suf : V) (hl' : NO E l') (hsuf : NO E suf) :
    SafeReachV q (bitVal b l') (bitVal read suf) next l' (bitVal b (bitVal w suf)) := by
  intro hl hr c hc
  have hr' : NO E (bitVal b (bitVal w suf)) := bitVal_nat b (bitVal_nat w hsuf)
  obtain ⟨c', hc'⟩ := numericConfCode_exists (nVN next) hl' hr'
  have hstep : NumericStep E c c' := by
    refine ⟨⟨nV q, bitVal b l', bitVal read suf⟩, ⟨nV next, l', bitVal b (bitVal w suf)⟩, hc, hc',
      ⟨nVN q, hl, hr⟩, ⟨nVN next, hl', hr'⟩, ⟨q, hq⟩, nVnm q,
      read, w, false, next, ?_, suf, bitVal_spec read hsuf, nVnm next,
      l', b, bitVal w suf, bitVal_spec b hl', rfl, bitVal_spec w hsuf, bitVal_spec b (bitVal_nat w hsuf)⟩
    rw [← fastRow_eq_literal hq]; exact hrow
  exact ⟨c', hc', internalReach_one hstep⟩
private theorem step0R {q next : Nat} {w : Bool} (hq : q < 207)
    (hrow : (fastRow q).1 = some (w, true, next)) (left suf : V) (hsuf : NO E suf) :
    SafeReachV q left (mV (nV 2) suf) next (bitVal w left) suf :=
  step_one_R (read := false) hq hrow left suf hsuf
private theorem step1R {q next : Nat} {w : Bool} (hq : q < 207)
    (hrow : (fastRow q).2 = some (w, true, next)) (left suf : V) (hsuf : NO E suf) :
    SafeReachV q left (aV (nV 1) (mV (nV 2) suf)) next (bitVal w left) suf :=
  step_one_R (read := true) hq hrow left suf hsuf
private theorem step0L {q next : Nat} {w b : Bool} (hq : q < 207)
    (hrow : (fastRow q).1 = some (w, false, next)) (l' suf : V) (hl' : NO E l') (hsuf : NO E suf) :
    SafeReachV q (bitVal b l') (mV (nV 2) suf) next l' (bitVal b (bitVal w suf)) :=
  step_one_L (read := false) hq hrow l' suf hl' hsuf
private theorem step1L {q next : Nat} {w b : Bool} (hq : q < 207)
    (hrow : (fastRow q).2 = some (w, false, next)) (l' suf : V) (hl' : NO E l') (hsuf : NO E suf) :
    SafeReachV q (bitVal b l') (aV (nV 1) (mV (nV 2) suf)) next l' (bitVal b (bitVal w suf)) :=
  step_one_L (read := true) hq hrow l' suf hl' hsuf
private theorem bitsToNat_append : ∀ as bs,
    bitsToNat (as ++ bs) = bitsToNat as + 2 ^ as.length * bitsToNat bs
  | [], bs => by simp [bitsToNat]
  | false :: as, bs => by
    simp only [List.cons_append, bitsToNat, List.length_cons, bitsToNat_append as bs, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ as.length) 2, Nat.mul_assoc]; omega
  | true :: as, bs => by
    simp only [List.cons_append, bitsToNat, List.length_cons, bitsToNat_append as bs, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ as.length) 2, Nat.mul_assoc]; omega
private theorem bitsToNat_replicate_true : ∀ k, bitsToNat (List.replicate k true) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [List.replicate_succ, bitsToNat, bitsToNat_replicate_true k, Nat.pow_succ]
    omega
private theorem bitsToNat_replicate_false : ∀ k, bitsToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, bitsToNat, bitsToNat_replicate_false k]
private theorem allFalse_sound : ∀ bs, allFalse bs = true → bitsToNat bs = 0
  | [], _ => rfl
  | false :: bs, h => by simp [bitsToNat, allFalse_sound bs h]
  | true :: _, h => by simp [allFalse] at h
private theorem allTrue_sound : ∀ bs, allTrue bs = true → bitsToNat bs = 2 ^ bs.length - 1
  | [], _ => rfl
  | true :: bs, h => by
    have h1 : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
    simp only [bitsToNat, List.length_cons, allTrue_sound bs h, Nat.pow_succ]; omega
  | false :: _, h => by simp [allTrue] at h
private theorem isOneBits_sound : ∀ bs, isOneBits bs = true → bitsToNat bs = 1
  | true :: bs, h => by simp [bitsToNat, allFalse_sound bs h]
  | false :: _, h => by simp [isOneBits] at h
  | [], h => by simp [isOneBits] at h
private theorem bitVal_cons_nV (b : Bool) (bs : List Bool) :
    (nV (bitsToNat (b :: bs)) : V) = bitVal b (nV (bitsToNat bs)) := by
  cases b with
  | false =>
    simp only [bitsToNat, bitVal, Bool.false_eq_true, ↓reduceIte]
    exact (mulV_numV 2 (bitsToNat bs)).symm
  | true =>
    simp only [bitsToNat, bitVal, ↓reduceIte]
    rw [mulV_numV 2 (bitsToNat bs), addV_numV 1 (2 * bitsToNat bs)]
private theorem popLeft_bitVal (l : List Bool) :
    (nV (bitsToNat l) : V) = bitVal (popLeft l).1 (nV (bitsToNat (popLeft l).2)) := by
  cases l with
  | nil =>
    simp only [popLeft, bitsToNat, bitVal, Bool.false_eq_true, ↓reduceIte]
    exact (mVz (nVN 2)).symm
  | cons b bs => exact bitVal_cons_nV b bs
private theorem bitVal_tape (b : Bool) (bs : List Bool) (suf : V) (hsuf : NO E suf) :
    aV (nV (bitsToNat (b :: bs))) (mV (p2V (nV (b :: bs).length)) suf) =
      bitVal b (aV (nV (bitsToNat bs)) (mV (p2V (nV bs.length)) suf)) := by
  have hlen : p2V (nV (b :: bs).length : V) = mV (nV 2) (p2V (nV bs.length)) := by
    show p2V (sV (nV bs.length : V)) = _
    exact p2V_succ (nVN bs.length)
  rw [bitVal_cons_nV b bs, hlen, mVa (nVN 2) (p2VN (nVN bs.length)) hsuf]
  cases b with
  | false =>
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte]
    rw [← aVLd (nVN 2) (nVN (bitsToNat bs)) _ (mVN (p2VN (nVN bs.length)) hsuf)]
  | true =>
    simp only [bitVal, ↓reduceIte]
    rw [aVa (nVN 1) (mVN (nVN 2) (nVN (bitsToNat bs))) _ (mVN (nVN 2) (mVN (p2VN (nVN bs.length)) hsuf)),
      ← aVLd (nVN 2) (nVN (bitsToNat bs)) _ (mVN (p2VN (nVN bs.length)) hsuf)]
private theorem stepBits_sound (q : Nat) (hq : q < 207) (l r : List Bool)
    (q' : Nat) (l' r' : List Bool) (h : stepBits q l r = some (q', l', r')) (suf : V) (hsuf : NO E suf) :
    SafeReachV q (nV (bitsToNat l)) (aV (nV (bitsToNat r)) (mV (p2V (nV r.length)) suf))
               q' (nV (bitsToNat l')) (aV (nV (bitsToNat r')) (mV (p2V (nV r'.length)) suf)) := by
  cases r with
  | nil => simp [stepBits] at h
  | cons b rs =>
    cases b with
    | false =>
      unfold stepBits at h; dsimp only at h
      cases hrow : (fastRow q).1 with
      | none =>
        rw [hrow] at h; injection h with h1; cases h1; exact SafeReachV.refl _ _ _
      | some tr =>
        rcases tr with ⟨w, dir, nq⟩
        rw [hrow] at h; dsimp only at h
        have hrN : NO E (aV (nV (bitsToNat rs)) (mV (p2V (nV rs.length)) suf)) :=
          aVN (nVN _) (mVN (p2VN (nVN _)) hsuf)
        cases dir with
        | true =>
          injection h with h1; cases h1
          rw [bitVal_tape false r' suf hsuf, bitVal_cons_nV w l]
          exact step_one_R (read := false) hq hrow (nV (bitsToNat l)) _ hrN
        | false =>
          cases l with
          | nil =>
            injection h with h1; cases h1
            have hl0 : (nV (bitsToNat []) : V) = bitVal false (nV (bitsToNat [])) := by
              simp only [bitsToNat, bitVal, Bool.false_eq_true, ↓reduceIte]; exact (mVz (nVN 2)).symm
            rw [bitVal_tape false rs suf hsuf, bitVal_tape false (w :: rs) suf hsuf, bitVal_tape w rs suf hsuf]
            have hs := step_one_L (read := false) (b := false) hq hrow (nV (bitsToNat [])) _ (nVN 0) hrN
            rwa [← hl0] at hs
          | cons lb ls =>
            injection h with h1; cases h1
            rw [bitVal_tape false rs suf hsuf, bitVal_cons_nV lb l',
              bitVal_tape lb (w :: rs) suf hsuf, bitVal_tape w rs suf hsuf]
            exact step_one_L (read := false) (b := lb) hq hrow (nV (bitsToNat l')) _ (nVN _) hrN
    | true =>
      unfold stepBits at h; dsimp only at h
      cases hrow : (fastRow q).2 with
      | none =>
        rw [hrow] at h; injection h with h1; cases h1; exact SafeReachV.refl _ _ _
      | some tr =>
        rcases tr with ⟨w, dir, nq⟩
        rw [hrow] at h; dsimp only at h
        have hrN : NO E (aV (nV (bitsToNat rs)) (mV (p2V (nV rs.length)) suf)) :=
          aVN (nVN _) (mVN (p2VN (nVN _)) hsuf)
        cases dir with
        | true =>
          injection h with h1; cases h1
          rw [bitVal_tape true r' suf hsuf, bitVal_cons_nV w l]
          exact step_one_R (read := true) hq hrow (nV (bitsToNat l)) _ hrN
        | false =>
          cases l with
          | nil =>
            injection h with h1; cases h1
            have hl0 : (nV (bitsToNat []) : V) = bitVal false (nV (bitsToNat [])) := by
              simp only [bitsToNat, bitVal, Bool.false_eq_true, ↓reduceIte]; exact (mVz (nVN 2)).symm
            rw [bitVal_tape true rs suf hsuf, bitVal_tape false (w :: rs) suf hsuf, bitVal_tape w rs suf hsuf]
            have hs := step_one_L (read := true) (b := false) hq hrow (nV (bitsToNat [])) _ (nVN 0) hrN
            rwa [← hl0] at hs
          | cons lb ls =>
            injection h with h1; cases h1
            rw [bitVal_tape true rs suf hsuf, bitVal_cons_nV lb l',
              bitVal_tape lb (w :: rs) suf hsuf, bitVal_tape w rs suf hsuf]
            exact step_one_L (read := true) (b := lb) hq hrow (nV (bitsToNat l')) _ (nVN _) hrN
private theorem runBits_sound (stop : Nat → Bool) :
    ∀ fuel q l r q' l' r', runBits stop fuel q l r = some (q', l', r') →
      stop q' = true ∧
      ∀ suf, NO E suf →
        SafeReachV q (nV (bitsToNat l)) (aV (nV (bitsToNat r)) (mV (p2V (nV r.length)) suf))
                   q' (nV (bitsToNat l')) (aV (nV (bitsToNat r')) (mV (p2V (nV r'.length)) suf))
  | fuel, q, l, r, q', l', r', h => by
    unfold runBits at h
    cases hst : stop q with
    | true =>
      rw [hst] at h; injection h with h1; cases h1
      exact ⟨hst, fun _ _ => SafeReachV.refl _ _ _⟩
    | false =>
      rw [hst] at h; dsimp only at h
      cases fuel with
      | zero => simp at h
      | succ fuel' =>
        dsimp only at h
        cases hble : Nat.ble 207 q with
        | true => rw [hble] at h; simp at h
        | false =>
          have hq : q < 207 := by
            apply Nat.lt_of_not_ge; intro hge
            have := Nat.ble_eq.mpr hge; rw [hble] at this; contradiction
          rw [hble] at h; dsimp only at h
          cases hstep : stepBits q l r with
          | none => rw [hstep] at h; simp at h
          | some mid =>
            rcases mid with ⟨qm, lm, rm⟩
            rw [hstep] at h; dsimp only at h
            obtain ⟨hst', hrest⟩ := runBits_sound stop fuel' qm lm rm q' l' r' h
            exact ⟨hst', fun suf hsuf =>
              (stepBits_sound q hq l r qm lm rm hstep suf hsuf).trans (hrest suf hsuf)⟩
private theorem fromGlobalSR {q q' : Nat} {l r l' r' : V} (h : PalomarZF207TMGadgets.SafeReachV E q l r q' l' r') :
    SafeReachV q l r q' l' r' := by
  intro hl hr c hc
  obtain ⟨q'v, c', hq'v, hc', hir⟩ := h hl hr (nV q) c (nVnm q) hc
  have hq'e : q'v = nV q' := nmU hq'v (nVnm q'); subst hq'e
  exact ⟨c', hc', hir⟩
private theorem scan_right_ones_keep (q : Nat) (hq : q < 207) (hrow : (fastRow q).2 = some (true, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (aV (oV n) (mV (p2V n) suf)) q (aV (oV n) (mV (p2V n) left)) suf :=
  fun n hn left suf hl hs => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hrow n (oV n) (p2V n) left suf
    (mV (p2V n) suf) (aV (oV n) (mV (p2V n) suf)) (mV (p2V n) left) (aV (oV n) (mV (p2V n) left))
    (oVS hn) (p2VS hn) hl hs (mVS (p2VN hn) hs) (aVS (oVN hn) (mVN (p2VN hn) hs))
    (mVS (p2VN hn) hl) (aVS (oVN hn) (mVN (p2VN hn) hl)))
private theorem scan_right_ones_erase (q : Nat) (hq : q < 207) (hrow : (fastRow q).2 = some (false, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (aV (oV n) (mV (p2V n) suf)) q (mV (p2V n) left) suf :=
  fun n hn left suf hl hs => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hrow n (oV n) (p2V n) left suf
    (mV (p2V n) suf) (aV (oV n) (mV (p2V n) suf)) (mV (p2V n) left)
    (oVS hn) (p2VS hn) hl hs (mVS (p2VN hn) hs) (aVS (oVN hn) (mVN (p2VN hn) hs)) (mVS (p2VN hn) hl))
private theorem scan_right_zeros_fill (q : Nat) (hq : q < 207) (hrow : (fastRow q).1 = some (true, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (mV (p2V n) suf) q (aV (oV n) (mV (p2V n) left)) suf :=
  fun n hn left suf hl hs => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hrow n (oV n) (p2V n) left suf
    (mV (p2V n) suf) (mV (p2V n) left) (aV (oV n) (mV (p2V n) left))
    (oVS hn) (p2VS hn) hl hs (mVS (p2VN hn) hs) (mVS (p2VN hn) hl) (aVS (oVN hn) (mVN (p2VN hn) hl)))
private theorem scan_right_zeros_keep (q : Nat) (hq : q < 207) (hrow : (fastRow q).1 = some (false, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (mV (p2V n) suf) q (mV (p2V n) left) suf :=
  fun n hn left suf hl hs => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hrow n (p2V n) left suf
    (mV (p2V n) suf) (mV (p2V n) left) (p2VS hn) hl hs (mVS (p2VN hn) hs) (mVS (p2VN hn) hl))
private theorem scan_left_ones (q : Nat) (hq : q < 207) (hrow : (fastRow q).2 = some (true, false, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q (aV (oV n) (mV (p2V n) left)) (aV (nV 1) (mV (nV 2) suf))
                 q left (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) suf)))) :=
  fun n hn left suf hl hs => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hrow n (oV n) (p2V n) left suf
    (mV (p2V n) left) (aV (oV n) (mV (p2V n) left)) (aV (nV 1) (mV (nV 2) suf))
    (mV (p2V n) (aV (nV 1) (mV (nV 2) suf))) (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) suf))))
    (oVS hn) (p2VS hn) hl hs (mVS (p2VN hn) hl) (aVS (oVN hn) (mVN (p2VN hn) hl))
    (bitVal_spec true hs) (mVS (p2VN hn) (aVN (nVN 1) (mVN (nVN 2) hs)))
    (aVS (oVN hn) (mVN (p2VN hn) (aVN (nVN 1) (mVN (nVN 2) hs)))))
private theorem scan_left_zeros (q : Nat) (hq : q < 207) (hrow : (fastRow q).1 = some (false, false, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q (mV (p2V n) left) (mV (nV 2) suf) q left (mV (p2V (sV n)) suf) :=
  fun n hn left suf hl hs => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hrow n (sV n) (p2V n) (p2V (sV n)) left suf
    (mV (p2V n) left) (mV (nV 2) suf) (mV (p2V (sV n)) suf)
    (p2VS hn) (sVS n) (p2VS (sVN hn)) hl hs (mVS (p2VN hn) hl) (bitVal_spec false hs) (mVS (p2VN (sVN hn)) hs))
private theorem shift_right_1_81_and_back_tail :
    ∀ t, NO E t → ∀ a L, NO E a → NO E L →
      SafeReachV 1 (aV (oV a) (mV (p2V a) L)) (tBV t) 50 (aV (oV (sV a)) (mV (p2V (sV a)) L)) (tBV (sV t)) :=
  fun t ht a L ha hL => fromGlobalSR (hZFC.sb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t (sV t) a (sV a) L
    (oV a) (p2V a) (mV (p2V a) L) (aV (oV a) (mV (p2V a) L))
    (oV (sV a)) (p2V (sV a)) (mV (p2V (sV a)) L) (aV (oV (sV a)) (mV (p2V (sV a)) L)) (tBV t) (tBV (sV t))
    (tBVS ht) (sVS t) (tBVS (sVN ht)) (oVS ha) (p2VS ha) hL (mVS (p2VN ha) hL) (aVS (oVN ha) (mVN (p2VN ha) hL))
    (sVS a) (oVS (sVN ha)) (p2VS (sVN ha)) (mVS (p2VN (sVN ha)) hL) (aVS (oVN (sVN ha)) (mVN (p2VN (sVN ha)) hL)))
private theorem scan_left_50_block {v left suf : V} (hv : NO E v) (hl : NO E left) (hs : NO E suf) :
    SafeReachV 50 (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left))) (mV (nV 2) suf)
               50 left (rBlkV v (mV (nV 2) suf)) := by
  have h1 := step0L (q := 50) (b := true) (by omega) rfl (aV (oV v) (mV (p2V v) (mV (nV 2) left))) suf
    (aVN (oVN hv) (mVN (p2VN hv) (mVN (nVN 2) hl))) hs
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1
  rw [oV_succ_mul hv (mVN (nVN 2) hl)] at h1
  rcases nCas v hv with hvz | ⟨v', hv'N, hv's⟩
  · have hv0 : v = zV := emU hvz zE; subst hv0
    rw [oV_zero, p2V_zero, one_mulV (mVN (nVN 2) hl), zaV _ (mVN (nVN 2) hl)] at h1
    have h2 := step1L (q := 38) (b := false) (by omega) rfl left (mV (nV 2) suf) hl (mVN (nVN 2) hs)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h2
    have hrb0 : mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) = rBlkV zV (mV (nV 2) suf) := by
      unfold rBlkV
      have ho1 : oV (sV (zV : V)) = nV 1 := oV_num 1
      have hp1 : p2V (sV (zV : V)) = nV 2 := p2V_num 1
      rw [ho1, hp1]
    rw [hrb0] at h2
    exact h1.trans h2
  · have hveq : v = sV v' := suU hv's (sVS v'); subst hveq
    have h2 := step1L (q := 38) (b := true) (by omega) rfl (aV (oV v') (mV (p2V v') (mV (nV 2) left))) (mV (nV 2) suf)
      (aVN (oVN hv'N) (mVN (p2VN hv'N) (mVN (nVN 2) hl))) (mVN (nVN 2) hs)
    simp only [bitVal, ↓reduceIte] at h2
    rw [oV_succ_mul hv'N (mVN (nVN 2) hl)] at h2
    have h3 := scan_left_ones 50 (by omega) rfl v' hv'N (mV (nV 2) left) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))
      (mVN (nVN 2) hl) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))
    have h3out : aV (oV v') (mV (p2V v') (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) =
        aV (oV (sV (sV v'))) (mV (p2V (sV (sV v'))) (mV (nV 2) suf)) := by
      rw [oV_shift_left hv'N (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))),
        oV_shift_left (sVN hv'N) (mVN (nVN 2) hs)]
    rw [h3out] at h3
    have h4 := step1L (q := 50) (b := false) (by omega) rfl left
      (aV (oV (sV v')) (mV (p2V (sV v')) (mV (nV 2) suf))) hl (aVN (oVN (sVN hv'N)) (mVN (p2VN (sVN hv'N)) (mVN (nVN 2) hs)))
    simp only [bvT, bvF] at h4
    rw [oV_succ_mul (sVN hv'N) (mVN (nVN 2) hs)] at h4
    unfold rBlkV
    exact ((h1.trans h2).trans h3).trans h4
private def ListNat {V : Type} {E : V → V → Prop} [ZFC V E] : List V → Prop
  | [] => True
  | v :: vs => NO E v ∧ ListNat vs
private theorem listNat_cons {v : V} {vs : List V} (hv : NO E v) (hvs : ListNat vs) : ListNat (v :: vs) := ⟨hv, hvs⟩
private theorem z0aV {x : V} (hx : NO E x) : aV (nV 0) x = x := zaV x hx
private theorem listNat_append : ∀ {a b : List V}, ListNat a → ListNat b → ListNat (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ⟨hv, ha⟩, hb => ⟨hv, listNat_append ha hb⟩
private theorem listNat_reverse_aux : ∀ (a b : List V), ListNat a → ListNat b → ListNat (a.reverseAux b)
  | [], _, _, hb => hb
  | v :: vs, b, ⟨hv, ha⟩, hb => listNat_reverse_aux vs (v :: b) ha ⟨hv, hb⟩
private theorem listNat_reverse {a : List V} (ha : ListNat a) : ListNat a.reverse :=
  listNat_reverse_aux a [] ha trivial
private noncomputable def regsSuffixPreV : List V → V → V
  | [], suf => suf
  | v :: vs, suf => rBlkV v (regsSuffixPreV vs suf)
private theorem regsSuffixPreV_nat : ∀ {pre : List V} {suf : V}, ListNat pre → NO E suf → NO E (regsSuffixPreV pre suf)
  | [], _, _, hs => hs
  | _ :: _, _, ⟨hv, hpre⟩, hs => rBlkV_nat hv (regsSuffixPreV_nat hpre hs)
private theorem regsSuffixPreV_append : ∀ (a b : List V) (suf : V),
    regsSuffixPreV (a ++ b) suf = regsSuffixPreV a (regsSuffixPreV b suf)
  | [], _, _ => rfl
  | _ :: a, b, suf => by simp only [List.cons_append, regsSuffixPreV, regsSuffixPreV_append a b suf]
private theorem regsSuffixPreV_even : ∀ pre x, ListNat pre → NO E x →
    ∃ y, NO E y ∧ regsSuffixPreV pre (mV (nV 2) x) = mV (nV 2) y
  | [], x, _, hx => ⟨x, hx, rfl⟩
  | v :: vs, x, ⟨hv, hvs⟩, hx =>
    ⟨aV (oV (sV v)) (mV (p2V (sV v)) (regsSuffixPreV vs (mV (nV 2) x))),
      aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (regsSuffixPreV_nat hvs (mVN (nVN 2) hx))), rfl⟩
private theorem tBV_even {t : V} (ht : NO E t) : ∃ y, NO E y ∧ tBV t = mV (nV 2) y := by
  rcases nCas t ht with hz | ⟨t', ht'N, ht's⟩
  · have := emU hz zE; subst this
    exact ⟨zV, zN, by rw [tBV_zero, mVz (nVN 2)]⟩
  · have := suU ht's (sVS t'); subst this
    refine ⟨aV (nV 3) (mV (nV 4) (tBV t')), aVN (nVN 3) (mVN (nVN 4) (tBVN ht'N)), ?_⟩
    rw [tBV_succ ht'N, aVLd (nVN 2) (nVN 3) _ (mVN (nVN 4) (tBVN ht'N)),
      mulV_numV 2 3, ← mVa (nVN 2) (nVN 4) (tBVN ht'N), mulV_numV 2 4]
private noncomputable def regsSuffixV (rs : List V) (t : V) : V := regsSuffixPreV rs (tBV t)
private theorem regsSuffixV_nat {rs : List V} {t : V} (hrs : ListNat rs) (ht : NO E t) : NO E (regsSuffixV rs t) :=
  regsSuffixPreV_nat hrs (tBVN ht)
private theorem regsSuffixV_append (a b : List V) (t : V) :
    regsSuffixV (a ++ b) t = regsSuffixPreV a (regsSuffixV b t) :=
  regsSuffixPreV_append a b (tBV t)
private theorem regsSuffixV_even {rs : List V} {t : V} (hrs : ListNat rs) (ht : NO E t) :
    ∃ y, NO E y ∧ regsSuffixV rs t = mV (nV 2) y := by
  obtain ⟨y0, hy0, htb⟩ := tBV_even ht
  unfold regsSuffixV; rw [htb]
  exact regsSuffixPreV_even rs y0 hrs hy0
private noncomputable def regsBitsV (rs : List V) (t : V) : V := aV (nV 1) (mV (nV 2) (regsSuffixV rs t))
private theorem regsBitsV_nat {rs : List V} {t : V} (hrs : ListNat rs) (ht : NO E t) : NO E (regsBitsV rs t) :=
  aVN (nVN 1) (mVN (nVN 2) (regsSuffixV_nat hrs ht))
private theorem regsBitsV_form {rs : List V} {t : V} (hrs : ListNat rs) (ht : NO E t) :
    ∃ s, NO E s ∧ regsBitsV rs t = aV (nV 1) (mV (nV 2) (mV (nV 2) s)) := by
  obtain ⟨s, hsN, hs⟩ := regsSuffixV_even hrs ht
  exact ⟨s, hsN, by unfold regsBitsV; rw [hs]⟩
private noncomputable def markedRegBlockV (v suf : V) : V := mV (nV 4) (aV (oV v) (mV (p2V v) suf))
private theorem markedRegBlockV_nat {v suf : V} (hv : NO E v) (hs : NO E suf) : NO E (markedRegBlockV v suf) :=
  mVN (nVN 4) (aVN (oVN hv) (mVN (p2VN hv) hs))
private theorem markedRegBlockV_eq {v suf : V} (hv : NO E v) (hs : NO E suf) :
    markedRegBlockV v suf = mV (nV 2) (mV (nV 2) (aV (oV v) (mV (p2V v) suf))) := by
  unfold markedRegBlockV
  rw [← mVa (nVN 2) (nVN 2) (aVN (oVN hv) (mVN (p2VN hv) hs)), mulV_numV 2 2]
private noncomputable def markedRegsBitsV (pre : List V) (v : V) (post : List V) (t : V) : V :=
  aV (nV 1) (mV (nV 2) (regsSuffixPreV pre (markedRegBlockV v (regsSuffixV post t))))
private theorem markedRegsBitsV_nat {pre : List V} {v : V} {post : List V} {t : V}
    (hpre : ListNat pre) (hv : NO E v) (hpost : ListNat post) (ht : NO E t) :
    NO E (markedRegsBitsV pre v post t) :=
  aVN (nVN 1) (mVN (nVN 2) (regsSuffixPreV_nat hpre (markedRegBlockV_nat hv (regsSuffixV_nat hpost ht))))
private noncomputable def shiftLeftRegsV : List V → V → V
  | [], left => left
  | v :: vs, left => shiftLeftRegsV vs (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left)))
private theorem shiftLeftRegsV_nat : ∀ {pre : List V} {left : V}, ListNat pre → NO E left → NO E (shiftLeftRegsV pre left)
  | [], _, _, hl => hl
  | v :: vs, _, ⟨hv, hpre⟩, hl =>
    shiftLeftRegsV_nat (pre := vs) hpre (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (mVN (nVN 2) hl)))
private theorem shiftLeftRegsV_append : ∀ (a b : List V) (left : V),
    shiftLeftRegsV (a ++ b) left = shiftLeftRegsV b (shiftLeftRegsV a left)
  | [], _, _ => rfl
  | _ :: a, b, left => by simp only [List.cons_append, shiftLeftRegsV, shiftLeftRegsV_append a b]
private theorem shiftLeftRegsV_odd : ∀ (pre : List V) (x : V), ListNat pre →
    (∃ y, NO E y ∧ x = aV (nV 1) (mV (nV 2) y)) →
    ∃ y, NO E y ∧ shiftLeftRegsV pre x = aV (nV 1) (mV (nV 2) y)
  | [], _, _, hx => hx
  | v :: vs, x, ⟨hv, hvs⟩, ⟨y, hyN, hxeq⟩ => by
    apply shiftLeftRegsV_odd vs _ hvs
    have hxN : NO E x := hxeq ▸ aVN (nVN 1) (mVN (nVN 2) hyN)
    refine ⟨aV (oV v) (mV (p2V v) (mV (nV 2) x)), aVN (oVN hv) (mVN (p2VN hv) (mVN (nVN 2) hxN)), ?_⟩
    exact (oV_succ_mul hv (mVN (nVN 2) hxN)).symm
private noncomputable def shiftLeftOutV : List V → V → V
  | [], suf => aV (nV 1) (mV (nV 2) suf)
  | u :: us, suf => aV (oV (sV u)) (mV (p2V (sV u)) (mV (nV 2) (shiftLeftOutV us suf)))
private theorem shiftLeftOutV_nat : ∀ {pre : List V} {suf : V}, ListNat pre → NO E suf → NO E (shiftLeftOutV pre suf)
  | [], _, _, hs => aVN (nVN 1) (mVN (nVN 2) hs)
  | _ :: _, _, ⟨hu, hus⟩, hs => aVN (oVN (sVN hu)) (mVN (p2VN (sVN hu)) (mVN (nVN 2) (shiftLeftOutV_nat hus hs)))
private theorem two_mul_shiftLeftOutV : ∀ (pre : List V) (suf : V),
    mV (nV 2) (shiftLeftOutV pre suf) = regsSuffixPreV pre (mV (nV 2) (aV (nV 1) (mV (nV 2) suf)))
  | [], _ => rfl
  | u :: us, suf => by
    simp only [shiftLeftOutV, regsSuffixPreV, rBlkV, two_mul_shiftLeftOutV us suf]
private theorem shiftLeftOutV_odd : ∀ (pre : List V) (suf : V), ListNat pre → NO E suf →
    ∃ y, NO E y ∧ shiftLeftOutV pre suf = aV (nV 1) (mV (nV 2) y)
  | [], suf, _, hs => ⟨suf, hs, rfl⟩
  | u :: us, suf, ⟨hu, hus⟩, hs => by
    have hsuN := shiftLeftOutV_nat hus hs
    refine ⟨aV (oV u) (mV (p2V u) (mV (nV 2) (shiftLeftOutV us suf))),
      aVN (oVN hu) (mVN (p2VN hu) (mVN (nVN 2) hsuN)), ?_⟩
    exact (oV_succ_mul hu (mVN (nVN 2) hsuN)).symm
private theorem mul4_eq_2_2 {x : V} (hx : NO E x) : mV (nV 4) x = mV (nV 2) (mV (nV 2) x) := by
  rw [← mVa (nVN 2) (nVN 2) hx, mulV_numV 2 2]
private theorem gadget_7_zero_reset {n l' suf : V} {b : Bool}
    (hn : NO E n) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV 7 (bitVal b l') (mV (p2V n) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))
               2 l' (bitVal b (mV (p2V n) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))) := by
  have hS : NO E (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) := aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))
  have h1 := scan_right_zeros_keep 7 (by omega) rfl n hn (bitVal b l') _ (bitVal_nat b hl') hS
  have h2 := step1R (q := 7) (by omega) rfl (mV (p2V n) (bitVal b l')) (mV (nV 2) suf) (mVN (nVN 2) hs)
  simp only [bvT, bvF] at h2
  have h3 := step0L (q := 10) (b := false) (by omega) rfl (mV (p2V n) (bitVal b l')) suf (mVN (p2VN hn) (bitVal_nat b hl')) hs
  simp only [bvT, bvF] at h3
  rcases nCas n hn with hnz | ⟨k, hkN, hks⟩
  · have hn0 := emU hnz zE; subst hn0
    rw [p2V_zero, one_mulV (bitVal_nat b hl')] at h1 h2 h3
    rw [one_mulV hS] at h1
    rw [p2V_zero, one_mulV hS]
    have h4 := step0L (q := 15) (b := b) (by omega) rfl l' (mV (nV 2) suf) hl' (mVN (nVN 2) hs)
    have h4' : bitVal b (bitVal true (mV (nV 2) suf)) = bitVal b (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) := rfl
    rw [h4'] at h4
    exact ((h1.trans h2).trans h3).trans h4
  · have hne := suU hks (sVS k); subst hne
    have h4 := step0L (q := 15) (b := false) (by omega) rfl (mV (p2V k) (bitVal b l')) (mV (nV 2) suf)
      (mVN (p2VN hkN) (bitVal_nat b hl')) (mVN (nVN 2) hs)
    simp only [bvT, bvF] at h4
    rw [← mVa (nVN 2) (p2VN hkN) (bitVal_nat b hl'), ← p2V_succ hkN] at h4
    have h5 := scan_left_zeros 2 (by omega) rfl k hkN (bitVal b l') (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) (bitVal_nat b hl') hS
    have h6 := step0L (q := 2) (b := b) (by omega) rfl l' (mV (p2V k) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))) hl' (mVN (p2VN hkN) hS)
    have h6r : mV (nV 2) (mV (p2V k) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))) =
        mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) := by
      rw [← mVa (nVN 2) (p2VN hkN) hS, ← p2V_succ hkN]
    have h6o : bitVal b (bitVal false (mV (p2V k) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))) =
        bitVal b (mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))) := by
      simp only [bvF]; rw [h6r]
    rw [h6r, h6o] at h6
    exact ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
private theorem gadget_fill_and_back {k l' suf : V} {b : Bool}
    (hk : NO E k) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV 34 (bitVal b l') (mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) suf)))
               3 l' (bitVal b (aV (oV (sV k)) (mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) suf))))) := by
  have hS : NO E (aV (nV 1) (mV (nV 2) suf)) := aVN (nVN 1) (mVN (nVN 2) hs)
  have h1 := scan_right_zeros_fill 34 (by omega) rfl (sV k) (sVN hk) (bitVal b l') _ (bitVal_nat b hl') hS
  have h2 := step1L (q := 34) (b := true) (by omega) rfl (aV (oV k) (mV (p2V k) (bitVal b l'))) suf
    (aVN (oVN hk) (mVN (p2VN hk) (bitVal_nat b hl'))) hs
  simp only [bvT, bvF] at h2
  rw [oV_succ_mul hk (bitVal_nat b hl')] at h2
  rcases nCas k hk with hkz | ⟨k', hk'N, hk's⟩
  · have hk0 := emU hkz zE; subst hk0
    rw [oV_zero, p2V_zero, one_mulV (bitVal_nat b hl'), zaV _ (bitVal_nat b hl')] at h2
    have h3 := step1L (q := 2) (b := b) (by omega) rfl l' (aV (nV 1) (mV (nV 2) suf)) hl' hS
    have h3r : bitVal b (bitVal true (aV (nV 1) (mV (nV 2) suf))) =
        bitVal b (aV (oV (sV (zV : V))) (mV (p2V (sV (zV : V))) (aV (nV 1) (mV (nV 2) suf)))) := by
      have ho1 : oV (sV (zV : V)) = nV 1 := oV_num 1
      have hp1 : p2V (sV (zV : V)) = nV 2 := p2V_num 1
      simp only [bvT, ho1, hp1]
    rw [h3r] at h3
    exact (h1.trans h2).trans h3
  · have hkeq := suU hk's (sVS k'); subst hkeq
    have h3 := step1L (q := 2) (b := true) (by omega) rfl (aV (oV k') (mV (p2V k') (bitVal b l')))
      (aV (nV 1) (mV (nV 2) suf)) (aVN (oVN hk'N) (mVN (p2VN hk'N) (bitVal_nat b hl'))) hS
    simp only [bvT, bvF] at h3
    rw [oV_succ_mul hk'N (bitVal_nat b hl')] at h3
    have h4 := scan_left_ones 3 (by omega) rfl k' hk'N (bitVal b l') (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))
      (bitVal_nat b hl') (aVN (nVN 1) (mVN (nVN 2) hS))
    have h4out : aV (oV k') (mV (p2V k') (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))))) =
        aV (nV 1) (mV (nV 2) (aV (oV (sV k')) (mV (p2V (sV k')) (aV (nV 1) (mV (nV 2) suf))))) := by
      rw [oV_shift_left hk'N (aVN (nVN 1) (mVN (nVN 2) hS)), oV_shift_left (sVN hk'N) hS, ← oV_succ_mul (sVN hk'N) hS]
    rw [h4out] at h4
    have h5 := step1L (q := 3) (b := b) (by omega) rfl l'
      (aV (oV (sV k')) (mV (p2V (sV k')) (aV (nV 1) (mV (nV 2) suf)))) hl'
      (aVN (oVN (sVN hk'N)) (mVN (p2VN (sVN hk'N)) hS))
    have h5i : aV (nV 1) (mV (nV 2) (aV (oV (sV k')) (mV (p2V (sV k')) (aV (nV 1) (mV (nV 2) suf))))) =
        aV (oV (sV (sV k'))) (mV (p2V (sV (sV k'))) (aV (nV 1) (mV (nV 2) suf))) := oV_succ_mul (sVN hk'N) hS
    have h5o : bitVal b (bitVal true (aV (oV (sV k')) (mV (p2V (sV k')) (aV (nV 1) (mV (nV 2) suf))))) =
        bitVal b (aV (oV (sV (sV k'))) (mV (p2V (sV (sV k'))) (aV (nV 1) (mV (nV 2) suf)))) := by
      simp only [bvT, h5i]
    rw [h5o] at h5
    exact (((h1.trans h2).trans h3).trans h4).trans h5
private theorem scan_left_3_block {v left suf : V} (hv : NO E v) (hl : NO E left) (hs : NO E suf) :
    SafeReachV 3 (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left))) (mV (nV 2) suf)
               3 left (rBlkV v (mV (nV 2) suf)) := by
  have h1 := step0L (q := 3) (b := true) (by omega) rfl (aV (oV v) (mV (p2V v) (mV (nV 2) left))) suf
    (aVN (oVN hv) (mVN (p2VN hv) (mVN (nVN 2) hl))) hs
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1
  rw [oV_succ_mul hv (mVN (nVN 2) hl)] at h1
  rcases nCas v hv with hvz | ⟨v', hv'N, hv's⟩
  · have hv0 := emU hvz zE; subst hv0
    rw [oV_zero, p2V_zero, one_mulV (mVN (nVN 2) hl), zaV _ (mVN (nVN 2) hl)] at h1
    have h2 := step1L (q := 4) (b := false) (by omega) rfl left (mV (nV 2) suf) hl (mVN (nVN 2) hs)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h2
    have hrb0 : mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) = rBlkV zV (mV (nV 2) suf) := by
      unfold rBlkV
      have ho1 : oV (sV (zV : V)) = nV 1 := oV_num 1
      have hp1 : p2V (sV (zV : V)) = nV 2 := p2V_num 1
      rw [ho1, hp1]
    rw [hrb0] at h2
    exact h1.trans h2
  · have hveq := suU hv's (sVS v'); subst hveq
    have h2 := step1L (q := 4) (b := true) (by omega) rfl (aV (oV v') (mV (p2V v') (mV (nV 2) left))) (mV (nV 2) suf)
      (aVN (oVN hv'N) (mVN (p2VN hv'N) (mVN (nVN 2) hl))) (mVN (nVN 2) hs)
    simp only [bitVal, ↓reduceIte] at h2
    rw [oV_succ_mul hv'N (mVN (nVN 2) hl)] at h2
    have h3 := scan_left_ones 3 (by omega) rfl v' hv'N (mV (nV 2) left) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))
      (mVN (nVN 2) hl) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))
    have h3out : aV (oV v') (mV (p2V v') (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) =
        aV (oV (sV (sV v'))) (mV (p2V (sV (sV v'))) (mV (nV 2) suf)) := by
      rw [oV_shift_left hv'N (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))),
        oV_shift_left (sVN hv'N) (mVN (nVN 2) hs)]
    rw [h3out] at h3
    have h4 := step1L (q := 3) (b := false) (by omega) rfl left
      (aV (oV (sV v')) (mV (p2V (sV v')) (mV (nV 2) suf))) hl (aVN (oVN (sVN hv'N)) (mVN (p2VN (sVN hv'N)) (mVN (nVN 2) hs)))
    simp only [bvT, bvF] at h4
    rw [oV_succ_mul (sVN hv'N) (mVN (nVN 2) hs)] at h4
    unfold rBlkV
    exact ((h1.trans h2).trans h3).trans h4
private theorem scan_left_3_pre : ∀ pre left suf, ListNat pre → NO E left → NO E suf →
    SafeReachV 3 (shiftLeftRegsV pre left) (mV (nV 2) suf)
               3 left (regsSuffixPreV pre (mV (nV 2) suf))
  | [], _, _, _, _, _ => SafeReachV.refl _ _ _
  | v :: vs, left, suf, ⟨hv, hvs⟩, hl, hs => by
    simp only [shiftLeftRegsV, regsSuffixPreV]
    have h1 := scan_left_3_pre vs (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left))) suf hvs
      (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (mVN (nVN 2) hl))) hs
    obtain ⟨y, hyN, hy⟩ := regsSuffixPreV_even vs suf hvs hs
    have h2 := scan_left_3_block hv hl hyN
    rw [← hy] at h2
    exact h1.trans h2
private theorem scan_left_3_sent_ones {n l' suf : V} {b : Bool} (hn : NO E n) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV 3 (aV (oV (sV n)) (mV (p2V (sV n)) (bitVal b l'))) (mV (nV 2) suf)
               3 l' (bitVal b (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) := by
  have h1 := step0L (q := 3) (b := true) (by omega) rfl (aV (oV n) (mV (p2V n) (bitVal b l'))) suf
    (aVN (oVN hn) (mVN (p2VN hn) (bitVal_nat b hl'))) hs
  simp only [bvT, bvF] at h1
  rw [oV_succ_mul hn (bitVal_nat b hl')] at h1
  rcases nCas n hn with hnz | ⟨k, hkN, hks⟩
  · have hn0 := emU hnz zE; subst hn0
    rw [oV_zero, p2V_zero, one_mulV (bitVal_nat b hl'), zaV _ (bitVal_nat b hl')] at h1
    rw [oV_zero, p2V_zero, one_mulV (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))), zaV _ (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))]
    have h2 := step1L (q := 4) (b := b) (by omega) rfl l' (mV (nV 2) suf) hl' (mVN (nVN 2) hs)
    exact h1.trans h2
  · have hne := suU hks (sVS k); subst hne
    have h2 := step1L (q := 4) (b := true) (by omega) rfl (aV (oV k) (mV (p2V k) (bitVal b l'))) (mV (nV 2) suf)
      (aVN (oVN hkN) (mVN (p2VN hkN) (bitVal_nat b hl'))) (mVN (nVN 2) hs)
    simp only [bvT, bvF] at h2
    rw [oV_succ_mul hkN (bitVal_nat b hl')] at h2
    have h3 := scan_left_ones 3 (by omega) rfl k hkN (bitVal b l') (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))
      (bitVal_nat b hl') (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))
    have h3out : aV (oV k) (mV (p2V k) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) =
        aV (nV 1) (mV (nV 2) (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf)))) := by
      rw [oV_shift_left hkN (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))),
        oV_shift_left (sVN hkN) (mVN (nVN 2) hs), ← oV_succ_mul (sVN hkN) (mVN (nVN 2) hs)]
    rw [h3out] at h3
    have h4 := step1L (q := 3) (b := b) (by omega) rfl l'
      (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf))) hl'
      (aVN (oVN (sVN hkN)) (mVN (p2VN (sVN hkN)) (mVN (nVN 2) hs)))
    have h4o : bitVal b (bitVal true (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf)))) =
        bitVal b (aV (oV (sV k)) (mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))) := by
      simp only [bitVal, ↓reduceIte, oV_succ_mul (sVN hkN) (mVN (nVN 2) hs), ← oV_shift_left (sVN hkN) (mVN (nVN 2) hs)]
    rw [h4o] at h4
    exact ((h1.trans h2).trans h3).trans h4
private def regSkipState : Nat → Nat
  | 0 => 48 | 1 => 35 | 2 => 24 | 3 => 46 | 4 => 31 | 5 => 32 | 6 => 21 | 7 => 51 | _ => 56
private theorem regSkip_step : ∀ k, k < 9 →
    regSkipState k < 207 ∧
    (fastRow (regSkipState k)).2 = some (true, true, regSkipState k) ∧
    (fastRow (regSkipState k)).1 =
      some (false, true, match k with | 0 => 15 | k' + 1 => regSkipState k')
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => ⟨by decide, rfl, rfl⟩
  | _ + 9, h => by omega
private theorem skip_regs_right : ∀ (k : Nat) (pre : List V),
    k < 9 → pre.length = k → ListNat pre → ∀ left suf, NO E left → NO E suf →
      SafeReachV (regSkipState k) left (regsSuffixPreV pre (mV (nV 2) suf))
                 15 (mV (nV 2) (shiftLeftRegsV pre left)) suf
  | 0, [], _, _, _, left, suf, _, hs => by
    simp only [regsSuffixPreV, shiftLeftRegsV]
    exact step0R (q := 48) (by omega) rfl left suf hs
  | 0, _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ + 1, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | k + 1, v :: vs, hk, hlen, ⟨hv, hvs⟩, left, suf, hl, hs => by
    have ⟨hlt, _, h0row⟩ := regSkip_step (k + 1) hk
    simp only [regsSuffixPreV, rBlkV, shiftLeftRegsV]
    have hsuf1 := aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (regsSuffixPreV_nat hvs (mVN (nVN 2) hs)))
    have h0 := step0R hlt h0row left _ hsuf1
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h0
    have ⟨hlt', h1row', _⟩ := regSkip_step k (by omega)
    have h1 := scan_right_ones_keep (regSkipState k) hlt' h1row' (sV v) (sVN hv) (mV (nV 2) left)
      (regsSuffixPreV vs (mV (nV 2) suf)) (mVN (nVN 2) hl) (regsSuffixPreV_nat hvs (mVN (nVN 2) hs))
    have ih := skip_regs_right k vs (by omega) (by simp at hlen; omega) hvs
      (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left))) suf
      (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (mVN (nVN 2) hl))) hs
    exact (h0.trans h1).trans ih
private theorem gadget_mark_reg {k : Nat} {n l' v t : V} {b : Bool} {pre post : List V}
    (hk : k < 9) (hlen : pre.length = k) (hn : NO E n) (hl' : NO E l') (hv : NO E v) (ht : NO E t)
    (hpre : ListNat pre) (hpost : ListNat post) :
    SafeReachV (regSkipState k) (bitVal b l') (aV (oV n) (mV (p2V n) (regsBitsV (pre ++ v :: post) t)))
               3 l' (bitVal b (aV (oV n) (mV (p2V n) (markedRegsBitsV pre v post t)))) := by
  have ⟨hlt, h1row, _⟩ := regSkip_step k hk
  have hrw : aV (oV n) (mV (p2V n) (regsBitsV (pre ++ v :: post) t)) =
      aV (oV (sV n)) (mV (p2V (sV n)) (regsSuffixPreV pre (rBlkV v (regsSuffixV post t)))) := by
    unfold regsBitsV
    rw [regsSuffixV_append, show regsSuffixV (v :: post) t = rBlkV v (regsSuffixV post t) from rfl,
      oV_shift_left hn (regsSuffixPreV_nat hpre (rBlkV_nat hv (regsSuffixV_nat hpost ht)))]
  rw [hrw]
  have hsuf1 := regsSuffixPreV_nat hpre (rBlkV_nat hv (regsSuffixV_nat hpost ht))
  have h1 := scan_right_ones_keep (regSkipState k) hlt h1row (sV n) (sVN hn) (bitVal b l') _ (bitVal_nat b hl') hsuf1
  have h2 := skip_regs_right k pre hk hlen hpre (aV (oV (sV n)) (mV (p2V (sV n)) (bitVal b l')))
    (aV (oV (sV v)) (mV (p2V (sV v)) (regsSuffixV post t)))
    (aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) (bitVal_nat b hl')))
    (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (regsSuffixV_nat hpost ht)))
  let L0 := aV (oV (sV n)) (mV (p2V (sV n)) (bitVal b l'))
  have hL0N : NO E L0 := aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) (bitVal_nat b hl'))
  have h3 : SafeReachV 15 (mV (nV 2) (shiftLeftRegsV pre L0)) (aV (oV (sV v)) (mV (p2V (sV v)) (regsSuffixV post t)))
      2 (shiftLeftRegsV pre L0) (mV (nV 2) (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t))))) := by
    rw [← oV_succ_mul hv (regsSuffixV_nat hpost ht)]
    have hs := step1L (q := 15) (b := false) (by omega) rfl (shiftLeftRegsV pre L0)
      (aV (oV v) (mV (p2V v) (regsSuffixV post t))) (shiftLeftRegsV_nat hpre hL0N)
      (aVN (oVN hv) (mVN (p2VN hv) (regsSuffixV_nat hpost ht)))
    exact hs
  have hback : SafeReachV 2 (shiftLeftRegsV pre L0) (mV (nV 2) (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t)))))
      3 l' (bitVal b (aV (oV n) (mV (p2V n) (markedRegsBitsV pre v post t)))) := by
    cases hrev : pre.reverse with
    | nil =>
      have hpre0 : pre = [] := List.reverse_eq_nil_iff.mp hrev; subst hpre0
      simp only [shiftLeftRegsV, markedRegsBitsV, regsSuffixPreV]
      have hmv := aVN (oVN hv) (mVN (p2VN hv) (regsSuffixV_nat hpost ht))
      have ha := step0L (q := 2) (b := true) (by omega) rfl (aV (oV n) (mV (p2V n) (bitVal b l')))
        (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t))))
        (aVN (oVN hn) (mVN (p2VN hn) (bitVal_nat b hl'))) (mVN (nVN 2) hmv)
      simp only [bvT, bvF] at ha
      rw [oV_succ_mul hn (bitVal_nat b hl'), ← markedRegBlockV_eq hv (regsSuffixV_nat hpost ht)] at ha
      rw [← markedRegBlockV_eq hv (regsSuffixV_nat hpost ht)]
      have hmrbN := markedRegBlockV_nat hv (regsSuffixV_nat hpost ht)
      rcases nCas n hn with hnz | ⟨kn, hknN, hkns⟩
      · have hn0 := emU hnz zE; subst hn0
        rw [oV_zero, p2V_zero, one_mulV (bitVal_nat b hl'), zaV _ (bitVal_nat b hl')] at ha
        rw [oV_zero, p2V_zero, one_mulV (aVN (nVN 1) (mVN (nVN 2) hmrbN)), zaV _ (aVN (nVN 1) (mVN (nVN 2) hmrbN))]
        have hb := step1L (q := 2) (b := b) (by omega) rfl l' (markedRegBlockV v (regsSuffixV post t)) hl' hmrbN
        exact ha.trans hb
      · have hne := suU hkns (sVS kn); subst hne
        have hb := step1L (q := 2) (b := true) (by omega) rfl (aV (oV kn) (mV (p2V kn) (bitVal b l')))
          (markedRegBlockV v (regsSuffixV post t)) (aVN (oVN hknN) (mVN (p2VN hknN) (bitVal_nat b hl'))) hmrbN
        simp only [bvT, bvF] at hb
        rw [oV_succ_mul hknN (bitVal_nat b hl')] at hb
        have hc := scan_left_ones 3 (by omega) rfl kn hknN (bitVal b l')
          (aV (nV 1) (mV (nV 2) (markedRegBlockV v (regsSuffixV post t)))) (bitVal_nat b hl') (aVN (nVN 1) (mVN (nVN 2) hmrbN))
        have hd := step1L (q := 3) (b := b) (by omega) rfl l'
          (aV (oV (sV kn)) (mV (p2V (sV kn)) (markedRegBlockV v (regsSuffixV post t)))) hl'
          (aVN (oVN (sVN hknN)) (mVN (p2VN (sVN hknN)) hmrbN))
        have hdi : aV (nV 1) (mV (nV 2) (aV (oV (sV kn)) (mV (p2V (sV kn)) (markedRegBlockV v (regsSuffixV post t))))) =
            aV (oV kn) (mV (p2V kn) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (markedRegBlockV v (regsSuffixV post t))))))) := by
          rw [oV_succ_mul (sVN hknN) hmrbN, ← oV_shift_left (sVN hknN) hmrbN, ← oV_shift_left hknN (aVN (nVN 1) (mVN (nVN 2) hmrbN))]
        have hdo : bitVal b (bitVal true (aV (oV (sV kn)) (mV (p2V (sV kn)) (markedRegBlockV v (regsSuffixV post t))))) =
            bitVal b (aV (oV (sV kn)) (mV (p2V (sV kn)) (aV (nV 1) (mV (nV 2) (markedRegBlockV v (regsSuffixV post t)))))) := by
          simp only [bitVal, ↓reduceIte, oV_succ_mul (sVN hknN) hmrbN, ← oV_shift_left (sVN hknN) hmrbN]
        rw [hdi, hdo] at hd
        exact ((ha.trans hb).trans hc).trans hd
    | cons u us =>
      have hpre1 : pre = us.reverse ++ [u] := by have := congrArg List.reverse hrev; simpa using this
      have hpreRev : ListNat (u :: us) := hrev ▸ listNat_reverse hpre
      have huN : NO E u := hpreRev.1
      have husN : ListNat us.reverse := listNat_reverse hpreRev.2
      rw [hpre1, shiftLeftRegsV_append]
      simp only [shiftLeftRegsV, markedRegsBitsV, regsSuffixPreV_append, regsSuffixPreV]
      let Lu := shiftLeftRegsV us.reverse L0
      have hLuN : NO E Lu := shiftLeftRegsV_nat husN hL0N
      let mblk := markedRegBlockV v (regsSuffixV post t)
      have hmblkN : NO E mblk := markedRegBlockV_nat hv (regsSuffixV_nat hpost ht)
      have hmblk_eq : mV (nV 2) (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t)))) = mblk :=
        (markedRegBlockV_eq hv (regsSuffixV_nat hpost ht)).symm
      have h2u : SafeReachV 2 (aV (oV (sV u)) (mV (p2V (sV u)) (mV (nV 2) Lu)))
          (mV (nV 2) (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t)))))
          3 Lu (rBlkV u mblk) := by
        have ha := step0L (q := 2) (b := true) (by omega) rfl (aV (oV u) (mV (p2V u) (mV (nV 2) Lu)))
          (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t))))
          (aVN (oVN huN) (mVN (p2VN huN) (mVN (nVN 2) hLuN)))
          (mVN (nVN 2) (aVN (oVN hv) (mVN (p2VN hv) (regsSuffixV_nat hpost ht))))
        simp only [bvT, bvF] at ha
        rw [oV_succ_mul huN (mVN (nVN 2) hLuN), hmblk_eq] at ha
        rw [hmblk_eq]
        rcases nCas u huN with huz | ⟨u', hu'N, hu's⟩
        · have hu0 := emU huz zE; subst hu0
          rw [oV_zero, p2V_zero, one_mulV (mVN (nVN 2) hLuN), zaV _ (mVN (nVN 2) hLuN)] at ha
          have hb := step1L (q := 2) (b := false) (by omega) rfl Lu mblk hLuN hmblkN
          simp only [bvT, bvF] at hb
          have hr0 : mV (nV 2) (aV (nV 1) (mV (nV 2) mblk)) = rBlkV zV mblk := by
            unfold rBlkV
            have ho1 : oV (sV (zV : V)) = nV 1 := oV_num 1
            have hp1 : p2V (sV (zV : V)) = nV 2 := p2V_num 1
            rw [ho1, hp1]
          rw [hr0] at hb; exact ha.trans hb
        · have hue := suU hu's (sVS u'); subst hue
          have hb := step1L (q := 2) (b := true) (by omega) rfl (aV (oV u') (mV (p2V u') (mV (nV 2) Lu))) mblk
            (aVN (oVN hu'N) (mVN (p2VN hu'N) (mVN (nVN 2) hLuN))) hmblkN
          simp only [bvT, bvF] at hb
          rw [oV_succ_mul hu'N (mVN (nVN 2) hLuN)] at hb
          have hc := scan_left_ones 3 (by omega) rfl u' hu'N (mV (nV 2) Lu) (aV (nV 1) (mV (nV 2) mblk))
            (mVN (nVN 2) hLuN) (aVN (nVN 1) (mVN (nVN 2) hmblkN))
          have hcout : aV (oV u') (mV (p2V u') (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) mblk))))) =
              aV (oV (sV (sV u'))) (mV (p2V (sV (sV u'))) mblk) := by
            rw [oV_shift_left hu'N (aVN (nVN 1) (mVN (nVN 2) hmblkN)),
              oV_shift_left (sVN hu'N) hmblkN]
          rw [hcout] at hc
          have hd := step1L (q := 3) (b := false) (by omega) rfl Lu (aV (oV (sV u')) (mV (p2V (sV u')) mblk))
            hLuN (aVN (oVN (sVN hu'N)) (mVN (p2VN (sVN hu'N)) hmblkN))
          simp only [bvT, bvF] at hd
          rw [oV_succ_mul (sVN hu'N) hmblkN] at hd
          unfold rBlkV
          exact ((ha.trans hb).trans hc).trans hd
      have h3pre := scan_left_3_pre us.reverse L0 (aV (oV (sV u)) (mV (p2V (sV u)) mblk)) husN hL0N
        (aVN (oVN (sVN huN)) (mVN (p2VN (sVN huN)) hmblkN))
      obtain ⟨y, hyN, hy⟩ := regsSuffixPreV_even us.reverse (aV (oV (sV u)) (mV (p2V (sV u)) mblk)) husN
        (aVN (oVN (sVN huN)) (mVN (p2VN (sVN huN)) hmblkN))
      have h3sent := scan_left_3_sent_ones (b := b) hn hl' hyN
      rw [← hy] at h3sent
      exact (h2u.trans h3pre).trans h3sent
  exact ((h1.trans h2).trans h3).trans hback
private theorem scan_right_60_pre : ∀ pre left suf, ListNat pre → NO E left → NO E suf →
    SafeReachV 60 left (regsSuffixPreV pre suf) 60 (shiftLeftRegsV pre left) suf
  | [], _, _, _, _, _ => SafeReachV.refl _ _ _
  | v :: vs, left, suf, ⟨hv, hvs⟩, hl, hs => by
    simp only [regsSuffixPreV, rBlkV, shiftLeftRegsV]
    have hvsN := regsSuffixPreV_nat hvs hs
    have h0 := step0R (q := 60) (by omega) rfl left (aV (oV (sV v)) (mV (p2V (sV v)) (regsSuffixPreV vs suf)))
      (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hvsN))
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h0
    have h1 := step1R (q := 0) (by omega) rfl (mV (nV 2) left) (aV (oV v) (mV (p2V v) (regsSuffixPreV vs suf)))
      (aVN (oVN hv) (mVN (p2VN hv) hvsN))
    simp only [bitVal, ↓reduceIte] at h1
    rw [oV_succ_mul hv hvsN] at h1
    have h2 := scan_right_ones_keep 60 (by omega) rfl v hv (aV (nV 1) (mV (nV 2) (mV (nV 2) left)))
      (regsSuffixPreV vs suf) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hl))) hvsN
    rw [oV_shift_left hv (mVN (nVN 2) hl)] at h2
    exact ((h0.trans h1).trans h2).trans (scan_right_60_pre vs _ suf hvs
      (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (mVN (nVN 2) hl))) hs)
private theorem scan_left_50_pre : ∀ pre left suf, ListNat pre → NO E left → NO E suf →
    SafeReachV 50 (shiftLeftRegsV pre left) (mV (nV 2) suf) 50 left (regsSuffixPreV pre (mV (nV 2) suf))
  | [], _, _, _, _, _ => SafeReachV.refl _ _ _
  | v :: vs, left, suf, ⟨hv, hvs⟩, hl, hs => by
    simp only [shiftLeftRegsV, regsSuffixPreV]
    have h1 := scan_left_50_pre vs (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left))) suf hvs
      (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) (mVN (nVN 2) hl))) hs
    obtain ⟨y, hyN, hy⟩ := regsSuffixPreV_even vs suf hvs hs
    have h2 := scan_left_50_block hv hl hyN
    rw [← hy] at h2
    exact h1.trans h2
private theorem scan_left_50_sent_ones {n l suf : V} (hn : NO E n) (hl : NO E l) (hs : NO E suf) :
    SafeReachV 50 (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) l))) (mV (nV 2) suf)
               38 l (mV (nV 4) (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) := by
  have h1 := step0L (q := 50) (b := true) (by omega) rfl (aV (oV n) (mV (p2V n) (mV (nV 4) l))) suf
    (aVN (oVN hn) (mVN (p2VN hn) (mVN (nVN 4) hl))) hs
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1
  rw [oV_succ_mul hn (mVN (nVN 4) hl)] at h1
  rcases nCas n hn with hnz | ⟨k, hkN, hks⟩
  · have hn0 := emU hnz zE; subst hn0
    rw [oV_zero, p2V_zero, one_mulV (mVN (nVN 4) hl), zaV _ (mVN (nVN 4) hl)] at h1
    rw [oV_zero, p2V_zero, one_mulV (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))), zaV _ (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))]
    have h2 := step1L (q := 38) (b := false) (by omega) rfl (mV (nV 2) l) (mV (nV 2) suf) (mVN (nVN 2) hl) (mVN (nVN 2) hs)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h2
    rw [← mul4_eq_2_2 hl] at h2
    have h5 := step0L (q := 50) (b := false) (by omega) rfl l (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) hl
      (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h5
    rw [← mul4_eq_2_2 (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))] at h5
    exact (h1.trans h2).trans h5
  · have hne := suU hks (sVS k); subst hne
    have h2 := step1L (q := 38) (b := true) (by omega) rfl (aV (oV k) (mV (p2V k) (mV (nV 4) l))) (mV (nV 2) suf)
      (aVN (oVN hkN) (mVN (p2VN hkN) (mVN (nVN 4) hl))) (mVN (nVN 2) hs)
    simp only [bitVal, ↓reduceIte] at h2
    rw [oV_succ_mul hkN (mVN (nVN 4) hl)] at h2
    have h3 := scan_left_ones 50 (by omega) rfl k hkN (mV (nV 4) l) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))
      (mVN (nVN 4) hl) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))
    have h3out : aV (oV k) (mV (p2V k) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) =
        aV (nV 1) (mV (nV 2) (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf)))) := by
      rw [oV_shift_left hkN (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))),
        oV_shift_left (sVN hkN) (mVN (nVN 2) hs), ← oV_succ_mul (sVN hkN) (mVN (nVN 2) hs)]
    rw [h3out] at h3
    have h4 := step1L (q := 50) (b := false) (by omega) rfl (mV (nV 2) l)
      (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf))) (mVN (nVN 2) hl) (aVN (oVN (sVN hkN)) (mVN (p2VN (sVN hkN)) (mVN (nVN 2) hs)))
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h4
    rw [← mul4_eq_2_2 hl] at h4
    have h5 := step0L (q := 50) (b := false) (by omega) rfl l
      (aV (nV 1) (mV (nV 2) (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf))))) hl
      (aVN (nVN 1) (mVN (nVN 2) (aVN (oVN (sVN hkN)) (mVN (p2VN (sVN hkN)) (mVN (nVN 2) hs)))))
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h5
    have h5out : mV (nV 2) (mV (nV 2) (aV (nV 1) (mV (nV 2) (aV (oV (sV k)) (mV (p2V (sV k)) (mV (nV 2) suf)))))) =
        mV (nV 4) (aV (oV (sV k)) (mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))) := by
      rw [oV_succ_mul (sVN hkN) (mVN (nVN 2) hs), ← oV_shift_left (sVN hkN) (mVN (nVN 2) hs),
        ← mul4_eq_2_2 (aVN (oVN (sVN hkN)) (mVN (p2VN (sVN hkN)) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))))]
    rw [h5out] at h5
    exact (((h1.trans h2).trans h3).trans h4).trans h5
private theorem shift_right_1_81 : ∀ blocks a L suf, ListNat blocks → NO E a → NO E L → NO E suf →
    SafeReachV 1 (aV (oV a) (mV (p2V a) L)) (regsSuffixPreV blocks suf)
               1 (match blocks.reverse with
                  | [] => aV (oV a) (mV (p2V a) L)
                  | u :: us => aV (oV u) (mV (p2V u) (mV (nV 2) (shiftLeftRegsV us.reverse (aV (oV (sV a)) (mV (p2V (sV a)) L))))))
               suf
  | [], _, _, _, _, _, _, _ => SafeReachV.refl _ _ _
  | u :: us, a, L, suf, ⟨hu, hus⟩, ha, hL, hs => by
    simp only [regsSuffixPreV, rBlkV]
    have husN := regsSuffixPreV_nat hus hs
    have h0 := step0R (q := 1) (by omega) rfl (aV (oV a) (mV (p2V a) L))
      (aV (oV (sV u)) (mV (p2V (sV u)) (regsSuffixPreV us suf))) (aVN (oVN (sVN hu)) (mVN (p2VN (sVN hu)) husN))
    simp only [bitVal, ↓reduceIte] at h0; rw [oV_succ_mul ha hL] at h0
    have h1 := step1R (q := 81) (by omega) rfl (aV (oV (sV a)) (mV (p2V (sV a)) L))
      (aV (oV u) (mV (p2V u) (regsSuffixPreV us suf))) (aVN (oVN hu) (mVN (p2VN hu) husN))
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1; rw [oV_succ_mul hu husN] at h1
    have h2 := scan_right_ones_keep 1 (by omega) rfl u hu
      (mV (nV 2) (aV (oV (sV a)) (mV (p2V (sV a)) L))) (regsSuffixPreV us suf)
      (mVN (nVN 2) (aVN (oVN (sVN ha)) (mVN (p2VN (sVN ha)) hL))) husN
    have ih := shift_right_1_81 us u (mV (nV 2) (aV (oV (sV a)) (mV (p2V (sV a)) L))) suf hus hu
      (mVN (nVN 2) (aVN (oVN (sVN ha)) (mVN (p2VN (sVN ha)) hL))) hs
    have hstep := ((h0.trans h1).trans h2).trans ih
    cases hrev : us.reverse with
    | nil =>
      have hus0 : us = [] := List.reverse_eq_nil_iff.mp hrev; subst hus0
      simpa [shiftLeftRegsV] using hstep
    | cons w ws =>
      rw [hrev] at hstep
      have hrev2 : (u :: us).reverse = w :: (ws ++ [u]) := by simp [hrev]
      rw [hrev2]; dsimp only
      have hrev3 : (ws ++ [u]).reverse = u :: ws.reverse := by simp
      rw [hrev3]; simpa [shiftLeftRegsV] using hstep
private theorem gadget_inc_reg {n l v t : V} {pre post : List V}
    (hn : NO E n) (hl : NO E l) (hv : NO E v) (ht : NO E t)
    (hpre : ListNat pre) (hpost : ListNat post) :
    SafeReachV 60 (mV (nV 4) l) (aV (oV n) (mV (p2V n) (markedRegsBitsV pre v post t)))
               38 l (mV (nV 4) (aV (oV n) (mV (p2V n) (regsBitsV (pre ++ sV v :: post) (sV t))))) := by
  have hpreN := regsSuffixPreV_nat hpre (markedRegBlockV_nat hv (regsSuffixV_nat hpost ht))
  have hrw : aV (oV n) (mV (p2V n) (markedRegsBitsV pre v post t)) =
      aV (oV (sV n)) (mV (p2V (sV n)) (regsSuffixPreV pre (markedRegBlockV v (regsSuffixV post t)))) := by
    unfold markedRegsBitsV; rw [oV_shift_left hn hpreN]
  rw [hrw]
  have h1 := scan_right_ones_keep 60 (by omega) rfl (sV n) (sVN hn) (mV (nV 4) l) _ (mVN (nVN 4) hl) hpreN
  have hL0N := aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) (mVN (nVN 4) hl))
  have h2 := scan_right_60_pre pre (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) l)))
    (markedRegBlockV v (regsSuffixV post t)) hpre hL0N (markedRegBlockV_nat hv (regsSuffixV_nat hpost ht))
  let Lpre := shiftLeftRegsV pre (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) l)))
  have hLpreN : NO E Lpre := shiftLeftRegsV_nat hpre hL0N
  have hmrb := markedRegBlockV_eq hv (regsSuffixV_nat hpost ht)
  rw [hmrb] at h2
  have h3 := step0R (q := 60) (by omega) rfl Lpre (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t))))
    (mVN (nVN 2) (aVN (oVN hv) (mVN (p2VN hv) (regsSuffixV_nat hpost ht))))
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := step0R (q := 0) (by omega) rfl (mV (nV 2) Lpre) (aV (oV v) (mV (p2V v) (regsSuffixV post t)))
    (aVN (oVN hv) (mVN (p2VN hv) (regsSuffixV_nat hpost ht)))
  simp only [bitVal, ↓reduceIte] at h4
  have h5 := scan_right_ones_keep 1 (by omega) rfl v hv (aV (nV 1) (mV (nV 2) (mV (nV 2) Lpre)))
    (regsSuffixV post t) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hLpreN))) (regsSuffixV_nat hpost ht)
  rw [oV_shift_left hv (mVN (nVN 2) hLpreN)] at h5
  have h7 : SafeReachV 1 (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) Lpre))) (regsSuffixV post t)
      50 Lpre (rBlkV (sV v) (regsSuffixV post (sV t))) := by
    have h6 := shift_right_1_81 post (sV v) (mV (nV 2) Lpre) (tBV t) hpost (sVN hv) (mVN (nVN 2) hLpreN) (tBVN ht)
    cases hrev : post.reverse with
    | nil =>
      have hpost0 : post = [] := List.reverse_eq_nil_iff.mp hrev; subst hpost0
      have htail := shift_right_1_81_and_back_tail t ht (sV v) (mV (nV 2) Lpre) (sVN hv) (mVN (nVN 2) hLpreN)
      obtain ⟨yt, hytN, hyt⟩ := tBV_even (sVN ht)
      have hb := scan_left_50_block (sVN hv) hLpreN hytN
      rw [← hyt] at hb
      exact htail.trans hb
    | cons u us =>
      rw [hrev] at h6
      have hpost1 : post = us.reverse ++ [u] := by have := congrArg List.reverse hrev; simpa using this
      have hpostRev : ListNat (u :: us) := hrev ▸ listNat_reverse hpost
      have huN := hpostRev.1; have husN := listNat_reverse hpostRev.2
      let Lus := shiftLeftRegsV us.reverse (aV (oV (sV (sV v))) (mV (p2V (sV (sV v))) (mV (nV 2) Lpre)))
      have hLusN : NO E Lus := shiftLeftRegsV_nat husN (aVN (oVN (sVN (sVN hv))) (mVN (p2VN (sVN (sVN hv))) (mVN (nVN 2) hLpreN)))
      have htail := shift_right_1_81_and_back_tail t ht u (mV (nV 2) Lus) huN (mVN (nVN 2) hLusN)
      obtain ⟨yt, hytN, hyt⟩ := tBV_even (sVN ht)
      have hb1 := scan_left_50_block huN hLusN hytN
      rw [← hyt] at hb1
      have hb2 := scan_left_50_pre us.reverse (aV (oV (sV (sV v))) (mV (p2V (sV (sV v))) (mV (nV 2) Lpre)))
        (aV (oV (sV u)) (mV (p2V (sV u)) (tBV (sV t)))) husN
        (aVN (oVN (sVN (sVN hv))) (mVN (p2VN (sVN (sVN hv))) (mVN (nVN 2) hLpreN)))
        (aVN (oVN (sVN huN)) (mVN (p2VN (sVN huN)) (tBVN (sVN ht))))
      have hpost_eq : regsSuffixPreV us.reverse (rBlkV u (tBV (sV t))) = regsSuffixV post (sV t) := by
        unfold regsSuffixV; rw [hpost1, regsSuffixPreV_append]; rfl
      rw [show mV (nV 2) (aV (oV (sV u)) (mV (p2V (sV u)) (tBV (sV t)))) = rBlkV u (tBV (sV t)) from rfl, hpost_eq] at hb2
      obtain ⟨yp, hypN, hyp⟩ := regsSuffixV_even hpost (sVN ht)
      have hb3 := scan_left_50_block (sVN hv) hLpreN hypN
      rw [← hyp] at hb3
      exact (((h6.trans htail).trans hb1).trans hb2).trans hb3
  have h8 := scan_left_50_pre pre (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) l)))
    (aV (oV (sV (sV v))) (mV (p2V (sV (sV v))) (regsSuffixV post (sV t)))) hpre hL0N
    (aVN (oVN (sVN (sVN hv))) (mVN (p2VN (sVN (sVN hv))) (regsSuffixV_nat hpost (sVN ht))))
  obtain ⟨y2, hy2N, hy2⟩ := regsSuffixPreV_even pre (aV (oV (sV (sV v))) (mV (p2V (sV (sV v))) (regsSuffixV post (sV t))))
    hpre (aVN (oVN (sVN (sVN hv))) (mVN (p2VN (sVN (sVN hv))) (regsSuffixV_nat hpost (sVN ht))))
  have h9 := scan_left_50_sent_ones hn hl hy2N
  rw [← hy2] at h9
  have hres : aV (nV 1) (mV (nV 2) (regsSuffixPreV pre (rBlkV (sV v) (regsSuffixV post (sV t))))) =
      regsBitsV (pre ++ sV v :: post) (sV t) := by
    unfold regsBitsV; rw [regsSuffixV_append]; rfl
  rw [show mV (nV 2) (aV (oV (sV (sV v))) (mV (p2V (sV (sV v))) (regsSuffixV post (sV t)))) =
      rBlkV (sV v) (regsSuffixV post (sV t)) from rfl, hres] at h9
  rw [hmrb] at h1 ⊢
  exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h7).trans h8).trans h9
private theorem dec_shift_to_61 {n l v t : V} {pre post : List V}
    (hn : NO E n) (hl : NO E l) (hv : NO E v) (ht : NO E t)
    (hpre : ListNat pre) (hpost : ListNat post) :
    SafeReachV 1 (mV (nV 4) l) (aV (oV n) (mV (p2V n) (markedRegsBitsV pre v post t)))
               61 (mV (nV 2) (shiftLeftRegsV pre (aV (oV (sV (sV n))) (mV (p2V (sV (sV n))) (mV (nV 4) l)))))
               (aV (oV v) (mV (p2V v) (regsSuffixV post t))) := by
  have hpreN := regsSuffixPreV_nat hpre (markedRegBlockV_nat hv (regsSuffixV_nat hpost ht))
  have hrw : aV (oV n) (mV (p2V n) (markedRegsBitsV pre v post t)) =
      aV (oV (sV n)) (mV (p2V (sV n)) (regsSuffixPreV pre (markedRegBlockV v (regsSuffixV post t)))) := by
    unfold markedRegsBitsV; rw [oV_shift_left hn hpreN]
  rw [hrw]
  have h1 := scan_right_ones_keep 1 (by omega) rfl (sV n) (sVN hn) (mV (nV 4) l) _ (mVN (nVN 4) hl) hpreN
  have h2 := shift_right_1_81 pre (sV n) (mV (nV 4) l) (markedRegBlockV v (regsSuffixV post t))
    hpre (sVN hn) (mVN (nVN 4) hl) (markedRegBlockV_nat hv (regsSuffixV_nat hpost ht))
  have hmrb := markedRegBlockV_eq hv (regsSuffixV_nat hpost ht)
  rw [hmrb] at h1 h2 ⊢
  have hmvN := aVN (oVN hv) (mVN (p2VN hv) (regsSuffixV_nat hpost ht))
  cases hrev : pre.reverse with
  | nil =>
    rw [hrev] at h2
    have hpre0 : pre = [] := List.reverse_eq_nil_iff.mp hrev; subst hpre0
    simp only [shiftLeftRegsV]
    have h3 := step0R (q := 1) (by omega) rfl (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) l)))
      (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t)))) (mVN (nVN 2) hmvN)
    simp only [bitVal, ↓reduceIte] at h3; rw [oV_succ_mul (sVN hn) (mVN (nVN 4) hl)] at h3
    have h4 := step0R (q := 81) (by omega) rfl (aV (oV (sV (sV n))) (mV (p2V (sV (sV n))) (mV (nV 4) l)))
      (aV (oV v) (mV (p2V v) (regsSuffixV post t))) hmvN
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h4
    exact ((h1.trans h2).trans h3).trans h4
  | cons u us =>
    rw [hrev] at h2
    have hpre1 : pre = us.reverse ++ [u] := by have := congrArg List.reverse hrev; simpa using this
    have hpreRev : ListNat (u :: us) := hrev ▸ listNat_reverse hpre
    have huN := hpreRev.1; have husN := listNat_reverse hpreRev.2
    let Lu := shiftLeftRegsV us.reverse (aV (oV (sV (sV n))) (mV (p2V (sV (sV n))) (mV (nV 4) l)))
    have hLuN : NO E Lu := shiftLeftRegsV_nat husN (aVN (oVN (sVN (sVN hn))) (mVN (p2VN (sVN (sVN hn))) (mVN (nVN 4) hl)))
    have h3 := step0R (q := 1) (by omega) rfl (aV (oV u) (mV (p2V u) (mV (nV 2) Lu)))
      (mV (nV 2) (aV (oV v) (mV (p2V v) (regsSuffixV post t)))) (mVN (nVN 2) hmvN)
    simp only [bitVal, ↓reduceIte] at h3; rw [oV_succ_mul huN (mVN (nVN 2) hLuN)] at h3
    have h4 := step0R (q := 81) (by omega) rfl (aV (oV (sV u)) (mV (p2V (sV u)) (mV (nV 2) Lu)))
      (aV (oV v) (mV (p2V v) (regsSuffixV post t))) hmvN
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h4
    have hsh : shiftLeftRegsV pre (aV (oV (sV (sV n))) (mV (p2V (sV (sV n))) (mV (nV 4) l))) =
        aV (oV (sV u)) (mV (p2V (sV u)) (mV (nV 2) Lu)) := by
      rw [hpre1, shiftLeftRegsV_append]; rfl
    rw [hsh]
    exact ((h1.trans h2).trans h3).trans h4
private theorem gadget_dec_reg_nz {n l v' t : V} {pre post : List V}
    (hn : NO E n) (hl : NO E l) (hv' : NO E v') (ht : NO E t)
    (hpre : ListNat pre) (hpost : ListNat post) :
    SafeReachV 1 (mV (nV 4) l) (aV (oV n) (mV (p2V n) (markedRegsBitsV pre (sV v') post t)))
               38 l (mV (nV 4) (aV (oV (sV n)) (mV (p2V (sV n)) (regsBitsV (pre ++ v' :: post) t)))) := by
  have h1 := dec_shift_to_61 hn hl (sVN hv') ht hpre hpost
  let L0 := aV (oV (sV (sV n))) (mV (p2V (sV (sV n))) (mV (nV 4) l))
  have hL0N : NO E L0 := aVN (oVN (sVN (sVN hn))) (mVN (p2VN (sVN (sVN hn))) (mVN (nVN 4) hl))
  let Lpre := shiftLeftRegsV pre L0
  have hLpreN : NO E Lpre := shiftLeftRegsV_nat hpre hL0N
  have h2 := step1L (q := 61) (b := false) (by omega) rfl Lpre (aV (oV v') (mV (p2V v') (regsSuffixV post t)))
    hLpreN (aVN (oVN hv') (mVN (p2VN hv') (regsSuffixV_nat hpost ht)))
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h2
  rw [oV_succ_mul hv' (regsSuffixV_nat hpost ht)] at h2
  have h3 := scan_left_50_pre pre L0 (aV (oV (sV v')) (mV (p2V (sV v')) (regsSuffixV post t))) hpre hL0N
    (aVN (oVN (sVN hv')) (mVN (p2VN (sVN hv')) (regsSuffixV_nat hpost ht)))
  obtain ⟨y, hyN, hy⟩ := regsSuffixPreV_even pre (aV (oV (sV v')) (mV (p2V (sV v')) (regsSuffixV post t)))
    hpre (aVN (oVN (sVN hv')) (mVN (p2VN (sVN hv')) (regsSuffixV_nat hpost ht)))
  have h4 := scan_left_50_sent_ones (sVN hn) hl hyN
  rw [← hy] at h4
  have hres : aV (nV 1) (mV (nV 2) (regsSuffixPreV pre (rBlkV v' (regsSuffixV post t)))) =
      regsBitsV (pre ++ v' :: post) t := by
    unfold regsBitsV; rw [regsSuffixV_append]; rfl
  rw [show mV (nV 2) (aV (oV (sV v')) (mV (p2V (sV v')) (regsSuffixV post t))) =
      rBlkV v' (regsSuffixV post t) from rfl, hres] at h4
  exact ((h1.trans h2).trans h3).trans h4
private theorem shift_left_98_block {u l' suf : V} {b : Bool}
    (hu : NO E u) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV 98 (aV (oV u) (mV (p2V u) (mV (nV 2) (bitVal b l')))) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))
               98 l' (bitVal b (aV (nV 1) (mV (nV 2) (aV (oV u) (mV (p2V u) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf)))))))) := by
  have hs1N := aVN (nVN 1) (mVN (nVN 2) hs)
  rcases nCas u hu with huz | ⟨u', hu'N, hu's⟩
  · have hu0 := emU huz zE; subst hu0
    rw [oV_zero, p2V_zero, one_mulV (mVN (nVN 2) (bitVal_nat b hl')), zaV _ (mVN (nVN 2) (bitVal_nat b hl')),
      one_mulV (mVN (nVN 2) hs1N), zaV _ (mVN (nVN 2) hs1N)]
    have h1 := step1L (q := 98) (b := false) (by omega) rfl (bitVal b l') (aV (nV 1) (mV (nV 2) suf)) (bitVal_nat b hl') hs1N
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := step0L (q := 84) (b := b) (by omega) rfl l' (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))) hl' (mVN (nVN 2) hs1N)
    exact h1.trans h2
  · have hue := suU hu's (sVS u'); subst hue
    have h1 := step1L (q := 98) (b := true) (by omega) rfl (aV (oV u') (mV (p2V u') (mV (nV 2) (bitVal b l'))))
      (aV (nV 1) (mV (nV 2) suf)) (aVN (oVN hu'N) (mVN (p2VN hu'N) (mVN (nVN 2) (bitVal_nat b hl')))) hs1N
    simp only [bvT, bvF] at h1
    rw [oV_succ_mul hu'N (mVN (nVN 2) (bitVal_nat b hl'))] at h1
    have h2 := scan_left_ones 84 (by omega) rfl u' hu'N (mV (nV 2) (bitVal b l')) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf)))
      (mVN (nVN 2) (bitVal_nat b hl')) (mVN (nVN 2) hs1N)
    have h3 := step1L (q := 84) (b := false) (by omega) rfl (bitVal b l')
      (aV (oV u') (mV (p2V u') (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))) (bitVal_nat b hl')
      (aVN (oVN hu'N) (mVN (p2VN hu'N) (mVN (nVN 2) hs1N)))
    simp only [bvT, bvF] at h3
    rw [oV_succ_mul hu'N (mVN (nVN 2) hs1N)] at h3
    have h2out : aV (oV u') (mV (p2V u') (aV (nV 1) (mV (nV 2) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf)))))) =
        aV (oV (sV u')) (mV (p2V (sV u')) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf)))) :=
      oV_shift_left hu'N (mVN (nVN 2) hs1N)
    rw [h2out] at h2
    have h4 := step0L (q := 84) (b := b) (by omega) rfl l'
      (aV (oV (sV u')) (mV (p2V (sV u')) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))) hl'
      (aVN (oVN (sVN hu'N)) (mVN (p2VN (sVN hu'N)) (mVN (nVN 2) hs1N)))
    exact ((h1.trans h2).trans h3).trans h4
private theorem shift_left_98_clean : ∀ pre L' suf, ListNat pre → NO E L' → NO E suf →
    ∀ y, NO E y → shiftLeftRegsV pre (aV (nV 1) (mV (nV 2) L')) = aV (nV 1) (mV (nV 2) y) →
    SafeReachV 98 y (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))
               98 L' (aV (nV 1) (mV (nV 2) (shiftLeftOutV pre suf)))
  | [], L', _, _, hL', _, y, hyN, heq => by
    have hyeq : y = L' := tmInj hyN hL' (addV_cancel_left (nVN 1) (mVN (nVN 2) hyN) (mVN (nVN 2) hL') heq.symm)
    subst hyeq; exact SafeReachV.refl _ _ _
  | u :: us, L', suf, ⟨hu, hus⟩, hL', hs, y, hyN, heq => by
    simp only [shiftLeftRegsV] at heq
    have huL := aVN (oVN hu) (mVN (p2VN hu) (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) hL'))))
    rw [← oV_succ_mul hu (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) hL')))] at heq
    have h1 := shift_left_98_clean us (aV (oV u) (mV (p2V u) (mV (nV 2) (aV (nV 1) (mV (nV 2) L'))))) suf
      hus huL hs y hyN heq
    obtain ⟨s1, hs1N, hs1⟩ := shiftLeftOutV_odd us suf hus hs
    have h2 := shift_left_98_block (b := true) hu hL' hs1N
    simp only [bitVal, ↓reduceIte] at h2
    rw [← hs1, oV_succ_mul hu (mVN (nVN 2) (shiftLeftOutV_nat hus hs))] at h2
    exact h1.trans h2
private theorem gadget_dec_reg_z {n l' t : V} {b : Bool} {pre post : List V}
    (hn : NO E n) (hl' : NO E l') (ht : NO E t) (htne : ¬ Empty E t)
    (hpre : ListNat pre) (hpost : ListNat post) :
    SafeReachV 1 (mV (nV 4) (bitVal b l')) (aV (oV n) (mV (p2V n) (markedRegsBitsV pre zV post t)))
               126 l' (bitVal b (mV (nV 2) (aV (oV (sV n)) (mV (p2V (sV n)) (regsBitsV (pre ++ zV :: post) t))))) := by
  have hlN := bitVal_nat b hl'
  have h1 := dec_shift_to_61 hn hlN zN ht hpre hpost
  rw [oV_zero, p2V_zero, one_mulV (regsSuffixV_nat hpost ht), zaV _ (regsSuffixV_nat hpost ht)] at h1
  have hsuf_form : ∃ s', NO E s' ∧ regsSuffixV post t = mV (nV 2) (aV (nV 1) (mV (nV 2) s')) := by
    cases post with
    | nil =>
      rcases nCas t ht with htz | ⟨t', ht'N, ht's⟩
      · exact False.elim (htne htz)
      · have hte := suU ht's (sVS t'); subst hte
        refine ⟨aV (nV 1) (mV (nV 2) (tBV t')), aVN (nVN 1) (mVN (nVN 2) (tBVN ht'N)), ?_⟩
        unfold regsSuffixV regsSuffixPreV
        rw [tBV_succ ht'N, aVLd (nVN 2) (nVN 1) _ (mVN (nVN 2) (tBVN ht'N)), mulV_numV 2 1,
          ← aVa (nVN 1) (nVN 2) _ (mVN (nVN 2) (mVN (nVN 2) (tBVN ht'N))), addV_numV 1 2,
          aVLd (nVN 2) (nVN 3) _ (mVN (nVN 2) (mVN (nVN 2) (tBVN ht'N))), mulV_numV 2 3,
          ← mVa (nVN 2) (nVN 2) (mVN (nVN 2) (tBVN ht'N)),
          mulV_numV 2 2, ← mVa (nVN 4) (nVN 2) (tBVN ht'N), mulV_numV 4 2]
    | cons w ws =>
      exact ⟨aV (oV w) (mV (p2V w) (regsSuffixV ws t)),
        aVN (oVN hpost.1) (mVN (p2VN hpost.1) (regsSuffixV_nat hpost.2 ht)), by
        show rBlkV w (regsSuffixV ws t) = mV (nV 2) (aV (nV 1) (mV (nV 2) (aV (oV w) (mV (p2V w) (regsSuffixV ws t)))))
        unfold rBlkV; rw [oV_succ_mul hpost.1 (regsSuffixV_nat hpost.2 ht)]⟩
  obtain ⟨s', hs'N, hs'⟩ := hsuf_form
  rw [hs'] at h1
  let L0 := aV (oV (sV (sV n))) (mV (p2V (sV (sV n))) (mV (nV 4) (bitVal b l')))
  have hL0N : NO E L0 := aVN (oVN (sVN (sVN hn))) (mVN (p2VN (sVN (sVN hn))) (mVN (nVN 4) hlN))
  let Lpre := shiftLeftRegsV pre L0
  have hLpreN : NO E Lpre := shiftLeftRegsV_nat hpre hL0N
  have h2 := step0R (q := 61) (by omega) rfl (mV (nV 2) Lpre) (aV (nV 1) (mV (nV 2) s')) (aVN (nVN 1) (mVN (nVN 2) hs'N))
  simp only [bvT, bvF] at h2
  have h3 := step1L (q := 123) (b := true) (by omega) rfl (mV (nV 2) Lpre) s' (mVN (nVN 2) hLpreN) hs'N
  simp only [bvT, bvF] at h3
  have h4 := step1L (q := 98) (b := false) (by omega) rfl Lpre (aV (nV 1) (mV (nV 2) s')) hLpreN (aVN (nVN 1) (mVN (nVN 2) hs'N))
  simp only [bvT, bvF] at h4
  have hL0odd : L0 = aV (nV 1) (mV (nV 2) (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) (bitVal b l'))))) :=
    (oV_succ_mul (sVN hn) (mVN (nVN 4) hlN)).symm
  obtain ⟨yL, hyLN, hLpre_odd⟩ := shiftLeftRegsV_odd pre L0 hpre
    ⟨_, aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) (mVN (nVN 4) hlN)), hL0odd⟩
  have h5' := step0L (q := 84) (b := true) (by omega) rfl yL (mV (nV 2) (aV (nV 1) (mV (nV 2) s'))) hyLN
    (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) hs'N)))
  simp only [bvT, bvF] at h5'
  rw [← hLpre_odd] at h5'
  have h6 := shift_left_98_clean pre (aV (oV (sV n)) (mV (p2V (sV n)) (mV (nV 4) (bitVal b l'))))
    (mV (nV 2) (aV (nV 1) (mV (nV 2) s'))) hpre
    (aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) (mVN (nVN 4) hlN)))
    (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) hs'N))) yL hyLN (hL0odd ▸ hLpre_odd)
  let suf_all := shiftLeftOutV pre (mV (nV 2) (aV (nV 1) (mV (nV 2) s')))
  have hsuf_allN : NO E suf_all := shiftLeftOutV_nat hpre (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) hs'N)))
  have hsuf_even : mV (nV 2) suf_all = regsSuffixV (pre ++ zV :: post) t := by
    rw [two_mul_shiftLeftOutV, regsSuffixV_append]
    congr 1
    show mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) (aV (nV 1) (mV (nV 2) s'))))) = rBlkV zV (regsSuffixV post t)
    unfold rBlkV
    have ho1 : oV (sV (zV : V)) = nV 1 := oV_num 1
    have hp1 : p2V (sV (zV : V)) = nV 2 := p2V_num 1
    rw [hs', ho1, hp1]
  have h7 := step1L (q := 98) (b := true) (by omega) rfl (aV (oV n) (mV (p2V n) (mV (nV 4) (bitVal b l'))))
    suf_all (aVN (oVN hn) (mVN (p2VN hn) (mVN (nVN 4) hlN))) hsuf_allN
  simp only [bvT, bvF] at h7
  rw [oV_succ_mul hn (mVN (nVN 4) hlN)] at h7
  have h8 := scan_left_ones 84 (by omega) rfl n hn (mV (nV 4) (bitVal b l')) (mV (nV 2) suf_all) (mVN (nVN 4) hlN) (mVN (nVN 2) hsuf_allN)
  rw [oV_shift_left hn (mVN (nVN 2) hsuf_allN), ← oV_succ_mul hn (mVN (nVN 2) hsuf_allN)] at h8
  have h9 := step1L (q := 84) (b := false) (by omega) rfl (mV (nV 2) (bitVal b l'))
    (aV (oV n) (mV (p2V n) (mV (nV 2) suf_all))) (mVN (nVN 2) hlN) (aVN (oVN hn) (mVN (p2VN hn) (mVN (nVN 2) hsuf_allN)))
  simp only [bvT, bvF] at h9
  rw [← mul4_eq_2_2 hlN] at h9
  have h10 := step0L (q := 84) (b := false) (by omega) rfl (bitVal b l')
    (aV (nV 1) (mV (nV 2) (aV (oV n) (mV (p2V n) (mV (nV 2) suf_all))))) hlN
    (aVN (nVN 1) (mVN (nVN 2) (aVN (oVN hn) (mVN (p2VN hn) (mVN (nVN 2) hsuf_allN)))))
  simp only [bvT, bvF] at h10
  have h11 := step0L (q := 98) (b := b) (by omega) rfl l'
    (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (aV (oV n) (mV (p2V n) (mV (nV 2) suf_all))))))) hl'
    (aVN (nVN 1) (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) (aVN (oVN hn) (mVN (p2VN hn) (mVN (nVN 2) hsuf_allN)))))))
  have heq11 : bitVal b (bitVal false (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (aV (oV n) (mV (p2V n) (mV (nV 2) suf_all)))))))) =
      bitVal b (mV (nV 2) (aV (oV (sV n)) (mV (p2V (sV n)) (regsBitsV (pre ++ zV :: post) t)))) := by
    simp only [bvF]
    rw [oV_succ_mul hn (mVN (nVN 2) hsuf_allN), oV_succ_mul (sVN hn) (mVN (nVN 2) hsuf_allN),
      ← oV_shift_left (sVN hn) (mVN (nVN 2) hsuf_allN), hsuf_even]; rfl
  rw [heq11] at h11
  exact (((((((((h1.trans h2).trans h3).trans h4).trans h5').trans h6).trans h7).trans h8).trans h9).trans h10).trans h11
private theorem gadget_erase_and_reset {n l' suf : V} {b : Bool} (hn : NO E n) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV 10 (bitVal b l') (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))
               2 l' (bitVal b (mV (p2V n) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))) := by
  have hS := aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))
  rw [oV_shift_left hn (mVN (nVN 2) hs)]
  have h1 := scan_right_ones_erase 10 (by omega) rfl (sV n) (sVN hn) (bitVal b l') (mV (nV 2) suf) (bitVal_nat b hl') (mVN (nVN 2) hs)
  have h2 := step0L (q := 10) (b := false) (by omega) rfl (mV (p2V n) (bitVal b l')) suf (mVN (p2VN hn) (bitVal_nat b hl')) hs
  simp only [bvT, bvF] at h2
  rw [← mVa (nVN 2) (p2VN hn) (bitVal_nat b hl'), ← p2V_succ hn] at h2
  rcases nCas n hn with hnz | ⟨k, hkN, hks⟩
  · have hn0 := emU hnz zE; subst hn0
    rw [p2V_zero, one_mulV (bitVal_nat b hl')] at h2
    rw [p2V_zero, one_mulV hS]
    have h3 := step0L (q := 15) (b := b) (by omega) rfl l' (mV (nV 2) suf) hl' (mVN (nVN 2) hs)
    exact (h1.trans h2).trans h3
  · have hne := suU hks (sVS k); subst hne
    have h3 := step0L (q := 15) (b := false) (by omega) rfl (mV (p2V k) (bitVal b l')) (mV (nV 2) suf)
      (mVN (p2VN hkN) (bitVal_nat b hl')) (mVN (nVN 2) hs)
    simp only [bvT, bvF] at h3
    rw [← mVa (nVN 2) (p2VN hkN) (bitVal_nat b hl'), ← p2V_succ hkN] at h3
    have h4 := scan_left_zeros 2 (by omega) rfl k hkN (bitVal b l') (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) (bitVal_nat b hl') hS
    have h5 := step0L (q := 2) (b := b) (by omega) rfl l' (mV (p2V k) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))) hl' (mVN (p2VN hkN) hS)
    have h5r : mV (nV 2) (mV (p2V k) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))) =
        mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) := by
      rw [← mVa (nVN 2) (p2VN hkN) hS, ← p2V_succ hkN]
    have h5o : bitVal b (bitVal false (mV (p2V k) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))))) =
        bitVal b (mV (p2V (sV k)) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))) := by
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte]; rw [h5r]
    rw [h5r, h5o] at h5
    exact (((h1.trans h2).trans h3).trans h4).trans h5
private theorem regOfSkipState_sound {q k : Nat} (h : regOfSkipState q = some k) :
    k < 9 ∧ q = regSkipState k := by
  unfold regOfSkipState at h
  cases h1 : Nat.ble 57 q with
  | true => simp [h1] at h
  | false =>
  rw [h1] at h; dsimp only at h
  cases h2 : Nat.ble 35 q with
  | false =>
    rw [h2] at h; dsimp only at h
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    contradiction
  | true =>
    rw [h2] at h; dsimp only at h
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    split at h; · injection h with h; subst h; exact ⟨by omega, Nat.eq_of_beq_eq_true ‹_›⟩
    contradiction
private theorem splitLastTrue_none : ∀ bs, splitLastTrue bs = none → bitsToNat bs = 0
  | [], _ => rfl
  | b :: bs, h => by
    unfold splitLastTrue at h
    cases hs : splitLastTrue bs with
    | some _ => rw [hs] at h; contradiction
    | none =>
      rw [hs] at h
      cases b with
      | true => simp at h
      | false => simp [bitsToNat, splitLastTrue_none bs hs]
private theorem splitLastTrue_sound : ∀ l xs, splitLastTrue l = some xs →
    bitsToNat l = bitsToNat (xs ++ [true])
  | [], _, h => by simp [splitLastTrue] at h
  | b :: bs, xs, h => by
    unfold splitLastTrue at h
    cases hs : splitLastTrue bs with
    | some ys =>
      rw [hs] at h; injection h with h1; subst h1
      cases b <;> simp [bitsToNat, splitLastTrue_sound bs ys hs]
    | none =>
      rw [hs] at h
      cases b with
      | false => simp at h
      | true => simp at h; subst h; simp [bitsToNat, splitLastTrue_none bs hs]
private theorem zState_step0 {k : Nat} (hk : k < 6) {b : Bool} (l' suf : V) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV (zState k) (bitVal b l') (mV (nV 2) suf) (zState (k + 1)) l' (bitVal b (mV (nV 2) suf)) := by
  match k with
  | 0 => exact step0L (b := b) (by omega) (show (fastRow 3).1 = some (false, false, 4) from rfl) l' suf hl' hs
  | 1 => exact step0L (b := b) (by omega) (show (fastRow 4).1 = some (false, false, 6) from rfl) l' suf hl' hs
  | 2 => exact step0L (b := b) (by omega) (show (fastRow 6).1 = some (false, false, 9) from rfl) l' suf hl' hs
  | 3 => exact step0L (b := b) (by omega) (show (fastRow 9).1 = some (false, false, 14) from rfl) l' suf hl' hs
  | 4 => exact step0L (b := b) (by omega) (show (fastRow 14).1 = some (false, false, 22) from rfl) l' suf hl' hs
  | 5 => exact step0L (b := b) (by omega) (show (fastRow 22).1 = some (false, false, 33) from rfl) l' suf hl' hs
  | _ + 6 => omega
private theorem zState_step1 {k : Nat} (hk : k ≤ 6) {b : Bool} (l' suf : V) (hl' : NO E l') (hs : NO E suf) :
    SafeReachV (zState k) (bitVal b l') (aV (nV 1) (mV (nV 2) suf)) 3 l' (bitVal b (aV (nV 1) (mV (nV 2) suf))) := by
  match k with
  | 0 => exact step1L (b := b) (by omega) (show (fastRow 3).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | 1 => exact step1L (b := b) (by omega) (show (fastRow 4).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | 2 => exact step1L (b := b) (by omega) (show (fastRow 6).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | 3 => exact step1L (b := b) (by omega) (show (fastRow 9).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | 4 => exact step1L (b := b) (by omega) (show (fastRow 14).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | 5 => exact step1L (b := b) (by omega) (show (fastRow 22).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | 6 => exact step1L (b := b) (by omega) (show (fastRow 33).2 = some (true, false, 3) from rfl) l' suf hl' hs
  | _ + 7 => omega
private theorem scan_68_zeros : ∀ n : Nat, ∀ suf, NO E suf → SafeReachV 68 zV (mV (p2V (nV n)) suf) 68 zV suf
  | 0, suf, hs => by
    show SafeReachV 68 zV (mV (p2V (zV : V)) suf) 68 zV suf
    rw [p2V_zero, one_mulV hs]; exact SafeReachV.refl _ _ _
  | n + 1, suf, hs => by
    have hp : p2V (nV (n + 1) : V) = mV (nV 2) (p2V (nV n)) := p2V_succ (nVN n)
    rw [hp, mVa (nVN 2) (p2VN (nVN n)) hs]
    have s := step0R (by omega) (show (fastRow 68).1 = some (false, true, 68) from rfl) zV (mV (p2V (nV n)) suf) (mVN (p2VN (nVN n)) hs)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at s
    rw [mVz (nVN 2)] at s
    exact s.trans (scan_68_zeros n suf hs)
private theorem zState_finish_to_74 (Y : V) (hY : NO E Y) :
    SafeReachV 3 zV (mV (nV 2) (aV (nV 1) (mV (nV 2) Y))) 74 (nV 1) Y := by
  let X := aV (nV 1) (mV (nV 2) Y)
  have hXN : NO E X := aVN (nVN 1) (mVN (nVN 2) hY)
  have p2s : ∀ k : Nat, mV (nV 2) (mV (p2V (nV k)) X) = mV (p2V (nV (k + 1))) X := fun k => by
    rw [← mVa (nVN 2) (p2VN (nVN k)) hXN, ← p2V_succ (nVN k)]; rfl
  have zstep : ∀ k (hk : k < 6), SafeReachV (zState k) zV (mV (p2V (nV (k + 1))) X) (zState (k + 1)) zV (mV (p2V (nV (k + 2))) X) := fun k hk => by
    have h := zState_step0 (k := k) (b := false) hk zV (mV (p2V (nV k)) X) zN (mVN (p2VN (nVN k)) hXN)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h
    rw [mVz (nVN 2), p2s k, p2s (k + 1)] at h; exact h
  have s0 : mV (nV 2) X = mV (p2V (nV 1)) X := by rw [p2V_num 1]
  have s7 : SafeReachV 33 zV (mV (p2V (nV 7)) X) 68 zV (mV (p2V (nV 8)) X) := by
    have h := step0L (b := false) (by omega) (show (fastRow 33).1 = some (false, false, 68) from rfl) zV (mV (p2V (nV 6)) X) zN (mVN (p2VN (nVN 6)) hXN)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h
    rw [mVz (nVN 2), p2s 6, p2s 7] at h; exact h
  have s8 := scan_68_zeros 8 X hXN
  have s9 : SafeReachV 68 zV X 74 (nV 1) Y := by
    have := step1R (by omega) (show (fastRow 68).2 = some (true, true, 74) from rfl) zV Y hY
    simp only [bitVal, ↓reduceIte] at this
    rw [mVz (nVN 2), aVz (nVN 1)] at this; exact this
  rw [show mV (nV 2) (aV (nV 1) (mV (nV 2) Y)) = mV (p2V (nV 1)) X from s0]
  exact (((((((zstep 0 (by omega)).trans (zstep 1 (by omega))).trans (zstep 2 (by omega))).trans
    (zstep 3 (by omega))).trans (zstep 4 (by omega))).trans (zstep 5 (by omega))).trans s7).trans (s8.trans s9)
private theorem scan_zState_to_74 : ∀ xs k (b : Bool) (R : V), NO E R → k ≤ 6 → no7zeros k (b :: xs) = true →
    SafeReachV (zState k) (nV (bitsToNat (xs ++ [true]))) (bitVal b R)
               74 (nV 1) (aV (nV (bitsToNat (xs.reverse ++ [b]))) (mV (p2V (nV (xs.length + 1))) R))
  | [], k, b, R, hR, hk, hno => by
    have h1b : (nV 1 : V) = bitVal true zV := by simp only [bitVal, ↓reduceIte]; rw [mVz (nVN 2), aVz (nVN 1)]
    have h0b : (zV : V) = bitVal false zV := by simp only [bitVal, Bool.false_eq_true, ↓reduceIte]; exact (mVz (nVN 2)).symm
    cases b with
    | true =>
      have s1 := zState_step1 (b := true) hk zV R zN hR
      have s2 := zState_step1 (k := 0) (b := false) (by omega) zV (aV (nV 1) (mV (nV 2) R)) zN (aVN (nVN 1) (mVN (nVN 2) hR))
      have s3 := zState_finish_to_74 (aV (nV 1) (mV (nV 2) R)) (aVN (nVN 1) (mVN (nVN 2) hR))
      simp only [zState, bitVal, Bool.false_eq_true, ↓reduceIte] at s1 s2
      rw [mVz (nVN 2), aVz (nVN 1)] at s1
      rw [mVz (nVN 2)] at s2
      have hres : aV (nV (bitsToNat ([] ++ [true]))) (mV (p2V (nV 1)) R) = aV (nV 1) (mV (nV 2) R) := by
        simp only [List.nil_append, bitsToNat, Nat.mul_zero, Nat.add_zero]; rw [p2V_num 1]
      simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add, bitsToNat, Nat.mul_zero, Nat.add_zero]
      rw [p2V_num 1]
      exact (s1.trans s2).trans s3
    | false =>
      have hlt6 : k < 6 := by
        unfold no7zeros at hno
        cases h6 : Nat.ble 6 k with
        | true => rw [h6] at hno; simp at hno
        | false =>
          apply Nat.lt_of_not_ge; intro hge
          have := Nat.ble_eq.mpr hge; rw [h6] at this; contradiction
      have s1 := zState_step0 (b := true) hlt6 zV R zN hR
      have s2 := zState_step1 (k := k + 1) (b := false) (by omega) zV (mV (nV 2) R) zN (mVN (nVN 2) hR)
      have s3 := zState_finish_to_74 (mV (nV 2) R) (mVN (nVN 2) hR)
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at s1 s2
      rw [mVz (nVN 2), aVz (nVN 1)] at s1
      rw [mVz (nVN 2)] at s2
      simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add, bitsToNat, Nat.mul_zero, Nat.add_zero, bitVal, Bool.false_eq_true, ↓reduceIte]
      rw [p2V_num 1]; show SafeReachV (zState k) (nV 1) (mV (nV 2) R) 74 (nV 1) (aV zV (mV (nV 2) R))
      rw [zaV _ (mVN (nVN 2) hR)]
      exact (s1.trans s2).trans s3
  | x :: xs, k, b, R, hR, hk, hno => by
    have hrev : aV (nV (bitsToNat ((x :: xs).reverse ++ [b]))) (mV (p2V (nV ((x :: xs).length + 1))) R) =
        aV (nV (bitsToNat (xs.reverse ++ [x]))) (mV (p2V (nV (xs.length + 1))) (bitVal b R)) := by
      have ha : (x :: xs).reverse ++ [b] = (xs.reverse ++ [x]) ++ [b] := by simp [List.reverse_cons]
      have hrl : (xs.reverse ++ [x]).length = xs.length + 1 := by simp
      rw [ha, bitsToNat_append, hrl, ← addV_numV, ← mulV_numV, ← p2V_num (xs.length + 1)]
      have hps : p2V (nV ((x :: xs).length + 1) : V) = mV (p2V (nV (xs.length + 1))) (nV 2) := by
        show p2V (sV (nV (xs.length + 1) : V)) = _
        rw [p2V_succ (nVN _), mVc (nVN 2) (p2VN (nVN _))]
      rw [hps, mVa (p2VN (nVN _)) (nVN 2) hR]
      cases b with
      | false =>
        simp only [bitsToNat, bitVal, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        rw [show (nV 0 : V) = zV from rfl, mVz (p2VN (nVN _)), aVz (nVN _)]
      | true =>
        simp only [bitsToNat, bitVal, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        rw [aVa (nVN _) (mVN (p2VN (nVN _)) (nVN 1)) _ (mVN (p2VN (nVN _)) (mVN (nVN 2) hR)),
          ← aVLd (p2VN (nVN _)) (nVN 1) _ (mVN (nVN 2) hR)]
    rw [hrev]
    simp only [List.cons_append]
    rw [bitVal_cons_nV x (xs ++ [true])]
    cases b with
    | true =>
      have s1 := zState_step1 (b := x) hk (nV (bitsToNat (xs ++ [true]))) R (nVN _) hR
      exact s1.trans (scan_zState_to_74 xs 0 x (bitVal true R) (bitVal_nat true hR) (by omega) hno)
    | false =>
      have hlt6 : k < 6 := by
        unfold no7zeros at hno
        cases h6 : Nat.ble 6 k with
        | true => rw [h6] at hno; simp at hno
        | false =>
          apply Nat.lt_of_not_ge; intro hge
          have := Nat.ble_eq.mpr hge; rw [h6] at this; contradiction
      have hno' : no7zeros (k + 1) (x :: xs) = true := by
        unfold no7zeros at hno
        have h6 : Nat.ble 6 k = false := by
          cases hb : Nat.ble 6 k with
          | false => rfl
          | true => have := Nat.ble_eq.mp hb; omega
        rw [h6] at hno; exact hno
      have s1 := zState_step0 (b := x) hlt6 (nV (bitsToNat (xs ++ [true]))) R (nVN _) hR
      exact s1.trans (scan_zState_to_74 xs (k + 1) x (bitVal false R) (bitVal_nat false hR) (by omega) hno')
private theorem scan_2_to_74 : ∀ xs (b : Bool) (R : V), NO E R → okFrom2 (b :: xs) = true →
    SafeReachV 2 (nV (bitsToNat (xs ++ [true]))) (bitVal b R)
               74 (nV 1) (aV (nV (bitsToNat (xs.reverse ++ [b]))) (mV (p2V (nV (xs.length + 1))) R))
  | [], b, R, hR, _ => by
    cases b with
    | true =>
      have s1 := step1L (b := true) (by omega) (show (fastRow 2).2 = some (true, false, 3) from rfl) zV R zN hR
      have s2 := zState_step1 (k := 0) (b := false) (by omega) zV (aV (nV 1) (mV (nV 2) R)) zN (aVN (nVN 1) (mVN (nVN 2) hR))
      have s3 := zState_finish_to_74 (aV (nV 1) (mV (nV 2) R)) (aVN (nVN 1) (mVN (nVN 2) hR))
      simp only [zState, bitVal, Bool.false_eq_true, ↓reduceIte] at s1 s2
      rw [mVz (nVN 2), aVz (nVN 1)] at s1; rw [mVz (nVN 2)] at s2
      simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add, bitsToNat, Nat.mul_zero, Nat.add_zero]
      rw [p2V_num 1]; exact (s1.trans s2).trans s3
    | false =>
      have s1 := step0L (b := true) (by omega) (show (fastRow 2).1 = some (false, false, 2) from rfl) zV R zN hR
      have s2 := step1L (b := false) (by omega) (show (fastRow 2).2 = some (true, false, 3) from rfl) zV (mV (nV 2) R) zN (mVN (nVN 2) hR)
      have s3 := zState_finish_to_74 (mV (nV 2) R) (mVN (nVN 2) hR)
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at s1 s2
      rw [mVz (nVN 2), aVz (nVN 1)] at s1; rw [mVz (nVN 2)] at s2
      simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add, bitsToNat, Nat.mul_zero, Nat.add_zero, bitVal, Bool.false_eq_true, ↓reduceIte]
      rw [p2V_num 1]; show SafeReachV 2 (nV 1) (mV (nV 2) R) 74 (nV 1) (aV zV (mV (nV 2) R))
      rw [zaV _ (mVN (nVN 2) hR)]; exact (s1.trans s2).trans s3
  | x :: xs, b, R, hR, hok => by
    have hrev : aV (nV (bitsToNat ((x :: xs).reverse ++ [b]))) (mV (p2V (nV ((x :: xs).length + 1))) R) =
        aV (nV (bitsToNat (xs.reverse ++ [x]))) (mV (p2V (nV (xs.length + 1))) (bitVal b R)) := by
      have ha : (x :: xs).reverse ++ [b] = (xs.reverse ++ [x]) ++ [b] := by simp [List.reverse_cons]
      have hrl : (xs.reverse ++ [x]).length = xs.length + 1 := by simp
      rw [ha, bitsToNat_append, hrl, ← addV_numV, ← mulV_numV, ← p2V_num (xs.length + 1)]
      have hps : p2V (nV ((x :: xs).length + 1) : V) = mV (p2V (nV (xs.length + 1))) (nV 2) := by
        show p2V (sV (nV (xs.length + 1) : V)) = _
        rw [p2V_succ (nVN _), mVc (nVN 2) (p2VN (nVN _))]
      rw [hps, mVa (p2VN (nVN _)) (nVN 2) hR]
      cases b with
      | false =>
        simp only [bitsToNat, bitVal, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        rw [show (nV 0 : V) = zV from rfl, mVz (p2VN (nVN _)), aVz (nVN _)]
      | true =>
        simp only [bitsToNat, bitVal, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        rw [aVa (nVN _) (mVN (p2VN (nVN _)) (nVN 1)) _ (mVN (p2VN (nVN _)) (mVN (nVN 2) hR)),
          ← aVLd (p2VN (nVN _)) (nVN 1) _ (mVN (nVN 2) hR)]
    rw [hrev]; simp only [List.cons_append]; rw [bitVal_cons_nV x (xs ++ [true])]
    cases b with
    | true =>
      have s1 := step1L (b := x) (by omega) (show (fastRow 2).2 = some (true, false, 3) from rfl) (nV (bitsToNat (xs ++ [true]))) R (nVN _) hR
      exact s1.trans (scan_zState_to_74 xs 0 x (bitVal true R) (bitVal_nat true hR) (by omega) hok)
    | false =>
      have s1 := step0L (b := x) (by omega) (show (fastRow 2).1 = some (false, false, 2) from rfl) (nV (bitsToNat (xs ++ [true]))) R (nVN _) hR
      exact s1.trans (scan_2_to_74 xs x (bitVal false R) (bitVal_nat false hR) hok)
private theorem tape_append_V (a b : List Bool) (suf : V) (hsuf : NO E suf) :
    aV (nV (bitsToNat a)) (mV (p2V (nV a.length)) (aV (nV (bitsToNat b)) (mV (p2V (nV b.length)) suf))) =
      aV (nV (bitsToNat (a ++ b))) (mV (p2V (nV (a ++ b).length)) suf) := by
  rw [bitsToNat_append, List.length_append, ← addV_numV, ← addV_numV a.length b.length,
    p2V_add (nVN a.length) (nV b.length) (nVN b.length), aVLd (p2VN (nVN a.length)) (nVN _) _ (mVN (p2VN (nVN _)) hsuf),
    ← aVa (nVN _) (mVN (p2VN (nVN _)) (nVN _)) _ (mVN (p2VN (nVN _)) (mVN (p2VN (nVN _)) hsuf)),
    p2V_num a.length, mulV_numV, ← mVa (nVN (2 ^ a.length)) (p2VN (nVN b.length)) hsuf]
private theorem returnTo74From3_sound (l r l' r' : List Bool)
    (h : returnTo74From3 l r = some (l', r')) :
    ∀ suf, NO E suf →
      SafeReachV 3 (nV (bitsToNat l)) (aV (nV (bitsToNat r)) (mV (p2V (nV r.length)) suf))
                 74 (nV (bitsToNat l')) (aV (nV (bitsToNat r')) (mV (p2V (nV r'.length)) suf)) := by
  cases r with
  | nil => simp [returnTo74From3] at h
  | cons b rs =>
    unfold returnTo74From3 at h; dsimp only at h
    cases hs : splitLastTrue l with
    | none =>
      rw [hs] at h; dsimp only at h
      cases hr : runBits (fun x => Nat.beq x 74) 160 3 l (b :: rs) with
      | none => rw [hr] at h; contradiction
      | some res =>
      rcases res with ⟨q', l1, r1⟩; rw [hr] at h; dsimp only at h
      injection h with h1; cases h1
      obtain ⟨hq', hreach⟩ := runBits_sound (V := V) _ 160 3 l (b :: rs) q' l' r' hr
      have hq74 : q' = 74 := Nat.eq_of_beq_eq_true hq'; subst hq74
      exact hreach
    | some xs =>
      rw [hs] at h; dsimp only at h
      cases hno : no7zeros 0 (b :: xs) with
      | true =>
        rw [hno] at h; dsimp only at h; injection h with h1; cases h1
        intro suf hsuf
        have hl := splitLastTrue_sound l xs hs
        have hsc := scan_zState_to_74 xs 0 b (aV (nV (bitsToNat rs)) (mV (p2V (nV rs.length)) suf))
          (aVN (nVN _) (mVN (p2VN (nVN _)) hsuf)) (by omega) hno
        have h1 : xs.reverse ++ b :: rs = (xs.reverse ++ [b]) ++ rs := by simp
        have hrl : (xs.reverse ++ [b]).length = xs.length + 1 := by simp
        rw [hl, bitVal_tape b rs suf hsuf]
        rw [← hrl, tape_append_V (xs.reverse ++ [b]) rs suf hsuf, ← h1] at hsc
        simpa only [zState, bitsToNat, Nat.mul_zero, Nat.add_zero] using hsc
      | false =>
        rw [hno] at h; dsimp only at h
        cases hr : runBits (fun x => Nat.beq x 74) 160 3 l (b :: rs) with
        | none => rw [hr] at h; contradiction
        | some res =>
        rcases res with ⟨q', l1, r1⟩; rw [hr] at h; dsimp only at h
        injection h with h1; cases h1
        obtain ⟨hq', hreach⟩ := runBits_sound (V := V) _ 160 3 l (b :: rs) q' l' r' hr
        have hq74 : q' = 74 := Nat.eq_of_beq_eq_true hq'; subst hq74
        exact hreach
private theorem returnTo74From2_sound (l r l' r' : List Bool)
    (h : returnTo74From2 l r = some (l', r')) :
    ∀ suf, NO E suf →
      SafeReachV 2 (nV (bitsToNat l)) (aV (nV (bitsToNat r)) (mV (p2V (nV r.length)) suf))
                 74 (nV (bitsToNat l')) (aV (nV (bitsToNat r')) (mV (p2V (nV r'.length)) suf)) := by
  cases r with
  | nil => simp [returnTo74From2] at h
  | cons b rs =>
    unfold returnTo74From2 at h; dsimp only at h
    cases hs : splitLastTrue l with
    | none =>
      rw [hs] at h; dsimp only at h
      cases hr : runBits (fun x => Nat.beq x 74) 160 2 l (b :: rs) with
      | none => rw [hr] at h; contradiction
      | some res =>
      rcases res with ⟨q', l1, r1⟩; rw [hr] at h; dsimp only at h
      injection h with h1; cases h1
      obtain ⟨hq', hreach⟩ := runBits_sound (V := V) _ 160 2 l (b :: rs) q' l' r' hr
      have hq74 : q' = 74 := Nat.eq_of_beq_eq_true hq'; subst hq74
      exact hreach
    | some xs =>
      rw [hs] at h; dsimp only at h
      cases hok : okFrom2 (b :: xs) with
      | true =>
        rw [hok] at h; dsimp only at h; injection h with h1; cases h1
        intro suf hsuf
        have hl := splitLastTrue_sound l xs hs
        have hsc := scan_2_to_74 xs b (aV (nV (bitsToNat rs)) (mV (p2V (nV rs.length)) suf))
          (aVN (nVN _) (mVN (p2VN (nVN _)) hsuf)) hok
        have h1 : xs.reverse ++ b :: rs = (xs.reverse ++ [b]) ++ rs := by simp
        have hrl : (xs.reverse ++ [b]).length = xs.length + 1 := by simp
        rw [hl, bitVal_tape b rs suf hsuf]
        rw [← hrl, tape_append_V (xs.reverse ++ [b]) rs suf hsuf, ← h1] at hsc
        simpa only [bitsToNat, Nat.mul_zero, Nat.add_zero] using hsc
      | false =>
        rw [hok] at h; dsimp only at h
        cases hr : runBits (fun x => Nat.beq x 74) 160 2 l (b :: rs) with
        | none => rw [hr] at h; contradiction
        | some res =>
        rcases res with ⟨q', l1, r1⟩; rw [hr] at h; dsimp only at h
        injection h with h1; cases h1
        obtain ⟨hq', hreach⟩ := runBits_sound (V := V) _ 160 2 l (b :: rs) q' l' r' hr
        have hq74 : q' = 74 := Nat.eq_of_beq_eq_true hq'; subst hq74
        exact hreach
private theorem finishEraseBits_sound (q : Nat) (l r p5 : List Bool)
    (h : finishEraseBits q l r = some p5) :
    p5.length = 42 ∧
    ∀ m rs t, NO E m → ListNat rs → NO E t →
      SafeReachV q (nV (bitsToNat l)) (aV (nV (bitsToNat r)) (mV (p2V (nV r.length)) (aV (oV m) (mV (p2V m) (regsBitsV rs t)))))
                 74 (nV 1) (aV (nV (bitsToNat p5)) (mV (p2V (aV (nV 42) m)) (regsBitsV rs t))) := by
  unfold finishEraseBits at h
  cases h1 : runBits (fun x => Nat.beq x 10) 100 q l r with
  | none => rw [h1] at h; contradiction
  | some res4 =>
  rcases res4 with ⟨q4, l4, r4⟩; rw [h1] at h; dsimp only at h
  cases ht4 : allTrue r4 with
  | false => rw [ht4] at h; contradiction
  | true =>
  rw [ht4] at h; dsimp only at h
  cases h2 : returnTo74From2 (popLeft l4).2 ((popLeft l4).1 :: List.replicate r4.length false) with
  | none => rw [h2] at h; contradiction
  | some res5 =>
  rcases res5 with ⟨l5, r5⟩; rw [h2] at h; dsimp only at h
  cases hc : isOneBits l5 && Nat.beq r5.length 42 with
  | false => rw [hc] at h; contradiction
  | true =>
  rw [hc] at h; injection h with hp5; subst hp5
  have ⟨hl5, hr5⟩ := Bool.and_eq_true_iff.mp hc
  have hl5e : bitsToNat l5 = 1 := isOneBits_sound l5 hl5
  have hr5e : r5.length = 42 := Nat.eq_of_beq_eq_true hr5
  obtain ⟨hq4, hrw1⟩ := runBits_sound (V := V) _ 100 q l r q4 l4 r4 h1
  have hq4e : q4 = 10 := Nat.eq_of_beq_eq_true hq4; subst hq4e
  have hr4e : (nV (bitsToNat r4) : V) = oV (nV r4.length) := by rw [allTrue_sound r4 ht4, ← oV_num r4.length]
  have hret := returnTo74From2_sound (V := V) _ _ l5 r5 h2
  refine ⟨hr5e, fun m rs t hm hrs ht => ?_⟩
  have hrbN := regsBitsV_nat hrs ht
  have hs1 := hrw1 (aV (oV m) (mV (p2V m) (regsBitsV rs t))) (aVN (oVN hm) (mVN (p2VN hm) hrbN))
  have hs2 := hret (mV (p2V m) (regsBitsV rs t)) (mVN (p2VN hm) hrbN)
  rw [hl5e, hr5e, bitVal_tape (popLeft l4).1 (List.replicate r4.length false) _ (mVN (p2VN hm) hrbN)] at hs2
  rw [bitsToNat_replicate_false, List.length_replicate, z0aV (mVN (p2VN (nVN _)) (mVN (p2VN hm) hrbN)),
    ← mVa (p2VN (nVN _)) (p2VN hm) hrbN, ← p2V_add (nVN _) m hm] at hs2
  rw [hr4e, popLeft_bitVal l4, oV_add (nVN _) hm hrbN] at hs1
  obtain ⟨s, hsN, hs⟩ := regsBitsV_form hrs ht
  have hge := gadget_erase_and_reset (b := (popLeft l4).1) (aVN (nVN r4.length) hm) (nVN (bitsToNat (popLeft l4).2)) hsN
  rw [← hs] at hge
  rw [← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs2
  exact (hs1.trans hge).trans hs2
private def regs9ToList (rs : R9 V) : List V := [rs.r0, rs.r1, rs.r2, rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8]
private theorem regs9ToList_nat {rs : R9 V} (hrs : R9N E rs) : ListNat (regs9ToList rs) :=
  ⟨hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2.1, hrs.2.2.2.2.2.1, hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩
private theorem regsBitsV_spec {rs : R9 V} {t : V} (hrs : R9N E rs) (ht : NO E t) :
    RegsBitsV E rs t (regsBitsV (regs9ToList rs) t) := by
  have hln := regs9ToList_nat hrs
  refine ⟨tBV t,
    regsSuffixV [rs.r8] t, regsSuffixV [rs.r7, rs.r8] t, regsSuffixV [rs.r6, rs.r7, rs.r8] t,
    regsSuffixV [rs.r5, rs.r6, rs.r7, rs.r8] t, regsSuffixV [rs.r4, rs.r5, rs.r6, rs.r7, rs.r8] t,
    regsSuffixV [rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8] t,
    regsSuffixV [rs.r2, rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8] t,
    regsSuffixV [rs.r1, rs.r2, rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8] t,
    regsSuffixV (regs9ToList rs) t, nV 1, nV 2, mV (nV 2) (regsSuffixV (regs9ToList rs) t),
    tBVS ht,
    rBlkV_spec hrs.2.2.2.2.2.2.2.2 (tBVN ht),
    rBlkV_spec hrs.2.2.2.2.2.2.2.1 (regsSuffixV_nat ⟨hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.2.2.2.2.2.2.1 (regsSuffixV_nat ⟨hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.2.2.2.2.2.1 (regsSuffixV_nat ⟨hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.2.2.2.2.1 (regsSuffixV_nat ⟨hrs.2.2.2.2.2.1, hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.2.2.2.1 (regsSuffixV_nat ⟨hrs.2.2.2.2.1, hrs.2.2.2.2.2.1, hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.2.2.1 (regsSuffixV_nat ⟨hrs.2.2.2.1, hrs.2.2.2.2.1, hrs.2.2.2.2.2.1, hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.2.1 (regsSuffixV_nat ⟨hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2.1, hrs.2.2.2.2.2.1, hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    rBlkV_spec hrs.1 (regsSuffixV_nat ⟨hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2.1, hrs.2.2.2.2.2.1, hrs.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.1, hrs.2.2.2.2.2.2.2.2, trivial⟩ ht),
    nVnm 1, nVnm 2, mVS (nVN 2) (regsSuffixV_nat hln ht), aVS (nVN 1) (mVN (nVN 2) (regsSuffixV_nat hln ht))⟩
private theorem regsBitsV_unique {rs : R9 V} {t res : V} (hrs : R9N E rs) (ht : NO E t)
    (h : RegsBitsV E rs t res) : res = regsBitsV (regs9ToList rs) t := by
  rcases h with ⟨s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, one, two, prod, ht9, b8, b7, b6, b5, b4, b3, b2, b1, b0, h1, h2, hm, ha⟩
  have := (tBV_iff ht).mp ht9; subst this
  have := rBlkV_unique b8; subst this
  have := rBlkV_unique b7; subst this
  have := rBlkV_unique b6; subst this
  have := rBlkV_unique b5; subst this
  have := rBlkV_unique b4; subst this
  have := rBlkV_unique b3; subst this
  have := rBlkV_unique b2; subst this
  have := rBlkV_unique b1; subst this
  have := rBlkV_unique b0; subst this
  have := nmU h1 (nVnm 1); subst this
  have := nmU h2 (nVnm 2); subst this
  have hln := regs9ToList_nat hrs
  have := (mIff (nVN 2) (regsSuffixV_nat hln ht)).mp hm; subst this
  exact (aIff (nVN 1) (mVN (nVN 2) (regsSuffixV_nat hln ht))).mp ha
private theorem frameCodeV_iff {pref : Nat} {m : V} {rs : R9 V} {t code : V} :
    FrameCodeV E pref m rs t code ↔
      NO E m ∧ NO E t ∧ R9N E rs ∧
      NumericConfCode E ⟨nV 74, nV 1, aV (nV pref) (mV (p2V (aV (nV 42) m)) (regsBitsV (regs9ToList rs) t))⟩ code := by
  constructor
  · rintro ⟨hm, ht, hrs, q74, one, p42, prefV, exp, pexp, rb, prod, rightV, hq74, h1, h42, hpref, hexp, hpexp, hrb, hprod, hright, hcc⟩
    have := nmU hq74 (nVnm 74); subst this
    have := nmU h1 (nVnm 1); subst this
    have := nmU h42 (nVnm 42); subst this
    have := nmU hpref (nVnm pref); subst this
    have := (aIff (nVN 42) hm).mp hexp; subst this
    have := (p2V_iff (aVN (nVN 42) hm)).mp hpexp; subst this
    have := regsBitsV_unique hrs ht hrb; subst this
    have := (mIff (p2VN (aVN (nVN 42) hm)) (regsBitsV_nat (regs9ToList_nat hrs) ht)).mp hprod; subst this
    have := (aIff (nVN pref) (mVN (p2VN (aVN (nVN 42) hm)) (regsBitsV_nat (regs9ToList_nat hrs) ht))).mp hright; subst this
    exact ⟨hm, ht, hrs, hcc⟩
  · rintro ⟨hm, ht, hrs, hcc⟩
    have hrbN := regsBitsV_nat (regs9ToList_nat hrs) ht
    exact ⟨hm, ht, hrs, nV 74, nV 1, nV 42, nV pref, aV (nV 42) m, p2V (aV (nV 42) m),
      regsBitsV (regs9ToList rs) t, mV (p2V (aV (nV 42) m)) (regsBitsV (regs9ToList rs) t),
      aV (nV pref) (mV (p2V (aV (nV 42) m)) (regsBitsV (regs9ToList rs) t)),
      nVnm 74, nVnm 1, nVnm 42, nVnm pref, aVS (nVN 42) hm, p2VS (aVN (nVN 42) hm),
      regsBitsV_spec hrs ht, mVS (p2VN (aVN (nVN 42) hm)) hrbN,
      aVS (nVN pref) (mVN (p2VN (aVN (nVN 42) hm)) hrbN), hcc⟩
private theorem listSplitAt9 {k : Nat} (hk : k < 9) (rs : R9 V) (hrs : R9N E rs) :
    ∃ pre post, ListNat pre ∧ ListNat post ∧ pre.length = k ∧
      regs9ToList rs = pre ++ regGetV k rs :: post ∧
      ∀ w, regs9ToList (regSetV k w rs) = pre ++ w :: post := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrs
  match k, hk with
  | 0, _ => exact ⟨[], [rs.r1, rs.r2, rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8], trivial, ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 1, _ => exact ⟨[rs.r0], [rs.r2, rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8], ⟨h0, trivial⟩, ⟨h2, h3, h4, h5, h6, h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 2, _ => exact ⟨[rs.r0, rs.r1], [rs.r3, rs.r4, rs.r5, rs.r6, rs.r7, rs.r8], ⟨h0, h1, trivial⟩, ⟨h3, h4, h5, h6, h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 3, _ => exact ⟨[rs.r0, rs.r1, rs.r2], [rs.r4, rs.r5, rs.r6, rs.r7, rs.r8], ⟨h0, h1, h2, trivial⟩, ⟨h4, h5, h6, h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 4, _ => exact ⟨[rs.r0, rs.r1, rs.r2, rs.r3], [rs.r5, rs.r6, rs.r7, rs.r8], ⟨h0, h1, h2, h3, trivial⟩, ⟨h5, h6, h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 5, _ => exact ⟨[rs.r0, rs.r1, rs.r2, rs.r3, rs.r4], [rs.r6, rs.r7, rs.r8], ⟨h0, h1, h2, h3, h4, trivial⟩, ⟨h6, h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 6, _ => exact ⟨[rs.r0, rs.r1, rs.r2, rs.r3, rs.r4, rs.r5], [rs.r7, rs.r8], ⟨h0, h1, h2, h3, h4, h5, trivial⟩, ⟨h7, h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 7, _ => exact ⟨[rs.r0, rs.r1, rs.r2, rs.r3, rs.r4, rs.r5, rs.r6], [rs.r8], ⟨h0, h1, h2, h3, h4, h5, h6, trivial⟩, ⟨h8, trivial⟩, rfl, rfl, fun _ => rfl⟩
  | 8, _ => exact ⟨[rs.r0, rs.r1, rs.r2, rs.r3, rs.r4, rs.r5, rs.r6, rs.r7], [], ⟨h0, h1, h2, h3, h4, h5, h6, h7, trivial⟩, trivial, rfl, rfl, fun _ => rfl⟩
private theorem regGetV_nat {k : Nat} (hk : k < 9) {rs : R9 V} (hrs : R9N E rs) : NO E (regGetV k rs) := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrs
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7 | 8, _ => exact h8
private theorem regSetV_nat {k : Nat} (hk : k < 9) {rs : R9 V} {v : V} (hrs : R9N E rs) (hv : NO E v) : R9N E (regSetV k v rs) := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrs
  match k, hk with
  | 0, _ => exact ⟨hv, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | 1, _ => exact ⟨h0, hv, h2, h3, h4, h5, h6, h7, h8⟩
  | 2, _ => exact ⟨h0, h1, hv, h3, h4, h5, h6, h7, h8⟩
  | 3, _ => exact ⟨h0, h1, h2, hv, h4, h5, h6, h7, h8⟩
  | 4, _ => exact ⟨h0, h1, h2, h3, hv, h5, h6, h7, h8⟩
  | 5, _ => exact ⟨h0, h1, h2, h3, h4, hv, h6, h7, h8⟩
  | 6, _ => exact ⟨h0, h1, h2, h3, h4, h5, hv, h7, h8⟩
  | 7, _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, hv, h8⟩
  | 8, _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hv⟩
private theorem regReachV_of_safe {p1 p2 : List Bool} {rs1 rs2 : R9 V}
    (hrs2 : R9N E rs2)
    (h : ∀ m t, NO E m → NO E t → ¬ Empty E m → ¬ Empty E t →
      ∃ m' t', NO E m' ∧ NO E t' ∧ ¬ Empty E m' ∧ ¬ Empty E t' ∧
        SafeReachV 74 (nV 1) (aV (nV (bitsToNat p1)) (mV (p2V (aV (nV 42) m)) (regsBitsV (regs9ToList rs1) t)))
                   74 (nV 1) (aV (nV (bitsToNat p2)) (mV (p2V (aV (nV 42) m')) (regsBitsV (regs9ToList rs2) t')))) :
    RR E p1 rs1 p2 rs2 := by
  intro m t code hmNE htNE hfc
  obtain ⟨hm, ht, hrs1, hcc⟩ := frameCodeV_iff.mp hfc
  obtain ⟨m', t', hm', ht', hm'NE, ht'NE, hsr⟩ := h m t hm ht hmNE htNE
  obtain ⟨code', hcc', hir⟩ := hsr (nVN 1) (aVN (nVN _) (mVN (p2VN (aVN (nVN 42) hm)) (regsBitsV_nat (regs9ToList_nat hrs1) ht))) code hcc
  exact ⟨m', t', code', hm'NE, ht'NE, frameCodeV_iff.mpr ⟨hm', ht', hrs2, hcc'⟩, hir⟩
private theorem decodeLBits_sound_goto (pref pn : List Bool) (rs : R9 V)
    (hlen : pref.length = 42) (hrs : R9N E rs) (h : decodeLBits pref = .goto pn) :
    pn.length = 42 ∧ RR E pref rs pn rs := by
  unfold decodeLBits at h
  cases h0 : runBits isGadgetOrHalt 100 74 [true] pref with
  | none => rw [h0] at h; contradiction
  | some res1 =>
  rcases res1 with ⟨q1, l1, r1⟩; rw [h0] at h; dsimp only at h
  split at h; · contradiction
  split at h
  · cases hf1 : allFalse r1 <;> rw [hf1] at h; · contradiction
    dsimp only at h
    cases hret2 : returnTo74From3 _ _ <;> rw [hret2] at h; · contradiction
    rename_i res20; rcases res20 with ⟨l2_0, r2_0⟩; dsimp only at h
    cases h2 : runBits _ 100 74 l2_0 r2_0 <;> rw [h2] at h; · contradiction
    rename_i res2; rcases res2 with ⟨q2, l2, r2⟩; dsimp only at h
    cases hreg : regOfSkipState q2 <;> cases ht2 : allTrue r2 <;> rw [hreg, ht2] at h <;> try contradiction
    dsimp only at h
    cases hret3 : returnTo74From3 _ _ <;> rw [hret3] at h; · contradiction
    rename_i res30; rcases res30 with ⟨l3_0, r3_0⟩; dsimp only at h
    cases h3 : runBits _ 100 74 l3_0 r3_0 <;> rw [h3] at h; · contradiction
    rename_i res3; rcases res3 with ⟨q3, l3, r3⟩; dsimp only at h
    cases ht3 : allTrue r3 <;> rw [ht3] at h; · contradiction
    dsimp only at h
    cases l3 with
    | nil => contradiction
    | cons a l3a =>
      cases a <;> try contradiction
      cases l3a with
      | nil => contradiction
      | cons b l3' =>
        cases b <;> try contradiction
        dsimp only at h
        split at h
        · cases hf : finishEraseBits 38 _ _ <;> rw [hf] at h <;> contradiction
        · split at h
          · cases hf1' : finishEraseBits 38 _ _ <;> cases hf2' : finishEraseBits 126 _ _ <;> rw [hf1', hf2'] at h <;> contradiction
          · contradiction
  · obtain ⟨_, hrw0⟩ := runBits_sound (V := V) isGadgetOrHalt 100 74 [true] pref q1 l1 r1 h0
    cases hg : runBits (fun q => Nat.beq q 74 || Nat.beq q 7) 150 q1 l1 r1 with
    | none => rw [hg] at h; contradiction
    | some resg =>
    rcases resg with ⟨qg, lg, rg⟩; rw [hg] at h; dsimp only at h
    obtain ⟨_, hrwg⟩ := runBits_sound (V := V) _ 150 q1 l1 r1 qg lg rg hg
    split at h
    · rename_i hqg74
      have hqge : qg = 74 := Nat.eq_of_beq_eq_true hqg74; subst hqge
      cases hc : isOneBits lg && Nat.beq rg.length 42 with
      | false => rw [hc] at h; contradiction
      | true =>
      rw [hc] at h; injection h with hp; subst hp
      have ⟨hlg, hrg⟩ := Bool.and_eq_true_iff.mp hc
      have hlge := isOneBits_sound lg hlg
      have hrge : rg.length = 42 := Nat.eq_of_beq_eq_true hrg
      refine ⟨hrge, regReachV_of_safe hrs fun m t hm ht hmNE htNE => ⟨m, t, hm, ht, hmNE, htNE, ?_⟩⟩
      have hrbN := regsBitsV_nat (regs9ToList_nat hrs) ht
      have hs0 := hrw0 (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
      have hsg := hrwg (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
      rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs0
      rw [hlge, hrge, ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hsg
      exact hs0.trans hsg
    · split at h
      · rename_i _ hqg7
        have hqge : qg = 7 := Nat.eq_of_beq_eq_true hqg7; subst hqge
        cases hfg : allFalse rg with
        | true =>
          rw [hfg] at h; dsimp only at h
          cases h5 : returnTo74From2 (popLeft lg).2 ((popLeft lg).1 :: List.replicate rg.length false) with
          | none => rw [h5] at h; contradiction
          | some res5 =>
          rcases res5 with ⟨l5, r5⟩; rw [h5] at h; dsimp only at h
          cases hc : isOneBits l5 && Nat.beq r5.length 42 with
          | false => rw [hc] at h; contradiction
          | true =>
          rw [hc] at h; injection h with hp; subst hp
          have ⟨hl5, hr5⟩ := Bool.and_eq_true_iff.mp hc
          have hl5e := isOneBits_sound l5 hl5
          have hr5e : r5.length = 42 := Nat.eq_of_beq_eq_true hr5
          have hrg0 := allFalse_sound rg hfg
          have hret := returnTo74From2_sound (V := V) _ _ l5 r5 h5
          refine ⟨hr5e, regReachV_of_safe hrs fun m t hm ht hmNE htNE => ⟨m, t, hm, ht, hmNE, htNE, ?_⟩⟩
          have hrbN := regsBitsV_nat (regs9ToList_nat hrs) ht
          have hs0 := hrw0 (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
          have hsg := hrwg (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
          have hs5 := hret (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
          rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs0
          rw [hrg0, popLeft_bitVal lg, z0aV (mVN (p2VN (nVN _)) (mVN (p2VN hm) hrbN)),
            ← mVa (p2VN (nVN rg.length)) (p2VN hm) hrbN, ← p2V_add (nVN rg.length) m hm] at hsg
          rw [hl5e, hr5e, bitVal_tape (popLeft lg).1 (List.replicate rg.length false) _ (mVN (p2VN hm) hrbN),
            bitsToNat_replicate_false, List.length_replicate, z0aV (mVN (p2VN (nVN _)) (mVN (p2VN hm) hrbN)),
            ← mVa (p2VN (nVN _)) (p2VN hm) hrbN, ← p2V_add (nVN _) m hm,
            ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs5
          obtain ⟨s, hsN, hs⟩ := regsBitsV_form (regs9ToList_nat hrs) ht
          have hgz := gadget_7_zero_reset (b := (popLeft lg).1) (aVN (nVN rg.length) hm) (nVN (bitsToNat (popLeft lg).2)) hsN
          rw [← hs] at hgz
          exact ((hs0.trans hsg).trans hgz).trans hs5
        | false =>
          rw [hfg] at h; dsimp only at h
          cases h5 : runBits (fun q => Nat.beq q 74) 150 7 lg rg with
          | none => rw [h5] at h; contradiction
          | some res5 =>
          rcases res5 with ⟨q5, l5, r5⟩; rw [h5] at h; dsimp only at h
          cases hc : isOneBits l5 && Nat.beq r5.length 42 with
          | false => rw [hc] at h; contradiction
          | true =>
          rw [hc] at h; injection h with hp; subst hp
          have ⟨hl5, hr5⟩ := Bool.and_eq_true_iff.mp hc
          have hl5e := isOneBits_sound l5 hl5
          have hr5e : r5.length = 42 := Nat.eq_of_beq_eq_true hr5
          obtain ⟨hq5, hrw5⟩ := runBits_sound (V := V) _ 150 7 lg rg q5 l5 r5 h5
          have hq5e : q5 = 74 := Nat.eq_of_beq_eq_true hq5; subst hq5e
          refine ⟨hr5e, regReachV_of_safe hrs fun m t hm ht hmNE htNE => ⟨m, t, hm, ht, hmNE, htNE, ?_⟩⟩
          have hrbN := regsBitsV_nat (regs9ToList_nat hrs) ht
          have hs0 := hrw0 (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
          have hsg := hrwg (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
          have hs5 := hrw5 (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
          rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs0
          rw [hl5e, hr5e, ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs5
          exact (hs0.trans hsg).trans hs5
      · contradiction
private theorem decodeLBits_sound_inc (pref : List Bool) (k : Nat) (pn : List Bool) (rs : R9 V)
    (hlen : pref.length = 42) (hrs : R9N E rs) (h : decodeLBits pref = .inc k pn) :
    k < 9 ∧ pn.length = 42 ∧ ∀ v', Succ E (regGetV k rs) v' → RR E pref rs pn (regSetV k v' rs) := by
  unfold decodeLBits at h
  cases h0 : runBits isGadgetOrHalt 100 74 [true] pref with
  | none => rw [h0] at h; contradiction
  | some res1 =>
  rcases res1 with ⟨q1, l1, r1⟩; rw [h0] at h; dsimp only at h
  split at h; · contradiction
  split at h
  · rename_i _ hq34
    have hq34e := Nat.eq_of_beq_eq_true hq34; subst hq34e
    cases hf1 : allFalse r1 with
    | false => rw [hf1] at h; contradiction
    | true =>
    rw [hf1] at h; dsimp only at h
    cases hret2 : returnTo74From3 (popLeft l1).2 ((popLeft l1).1 :: List.replicate r1.length true) with
    | none => rw [hret2] at h; contradiction
    | some res20 =>
    rcases res20 with ⟨l2_0, r2_0⟩; rw [hret2] at h; dsimp only at h
    cases h2 : runBits (fun q => (regOfSkipState q).isSome) 100 74 l2_0 r2_0 with
    | none => rw [h2] at h; contradiction
    | some res2 =>
    rcases res2 with ⟨q2, l2, r2⟩; rw [h2] at h; dsimp only at h
    cases hreg : regOfSkipState q2 with
    | none => rw [hreg] at h; contradiction
    | some k' =>
    cases ht2 : allTrue r2 with
    | false => rw [hreg, ht2] at h; contradiction
    | true =>
    rw [hreg, ht2] at h; dsimp only at h
    obtain ⟨hk', hq2e⟩ := regOfSkipState_sound hreg; subst hq2e
    cases hret3 : returnTo74From3 (popLeft l2).2 ((popLeft l2).1 :: List.replicate r2.length true) with
    | none => rw [hret3] at h; contradiction
    | some res30 =>
    rcases res30 with ⟨l3_0, r3_0⟩; rw [hret3] at h; dsimp only at h
    cases h3 : runBits (fun q => Nat.beq q 60 || Nat.beq q 1) 100 74 l3_0 r3_0 with
    | none => rw [h3] at h; contradiction
    | some res3 =>
    rcases res3 with ⟨q3, l3, r3⟩; rw [h3] at h; dsimp only at h
    cases ht3 : allTrue r3 with
    | false => rw [ht3] at h; contradiction
    | true =>
    rw [ht3] at h; dsimp only at h
    cases l3 with
    | nil => contradiction
    | cons a l3a =>
    cases a with
    | true => contradiction
    | false =>
    cases l3a with
    | nil => contradiction
    | cons b l3' =>
    cases b with
    | true => contradiction
    | false =>
    dsimp only at h
    split at h
    · rename_i hq60
      have hq60e := Nat.eq_of_beq_eq_true hq60; subst hq60e
      cases hf : finishEraseBits 38 l3' (false :: false :: List.replicate r3.length true) with
      | none => rw [hf] at h; contradiction
      | some pn' =>
      rw [hf] at h; dsimp only at h; injection h with hk_eq hpn_eq; subst hk_eq; subst hpn_eq
      obtain ⟨_, hrw0⟩ := runBits_sound (V := V) _ 100 74 [true] pref 34 l1 r1 h0
      have hret2s := returnTo74From3_sound (V := V) _ _ l2_0 r2_0 hret2
      obtain ⟨_, hrw2⟩ := runBits_sound (V := V) _ 100 74 l2_0 r2_0 (regSkipState k') l2 r2 h2
      have hret3s := returnTo74From3_sound (V := V) _ _ l3_0 r3_0 hret3
      obtain ⟨_, hrw3⟩ := runBits_sound (V := V) _ 100 74 l3_0 r3_0 60 (false :: false :: l3') r3 h3
      obtain ⟨hltn, hfin⟩ := finishEraseBits_sound (V := V) 38 l3' (false :: false :: List.replicate r3.length true) pn' hf
      have hr1_0 := allFalse_sound r1 hf1
      have hr2_1 : (nV (bitsToNat r2) : V) = oV (nV r2.length) := by rw [allTrue_sound r2 ht2, ← oV_num r2.length]
      have hr3_1 : (nV (bitsToNat r3) : V) = oV (nV r3.length) := by rw [allTrue_sound r3 ht3, ← oV_num r3.length]
      have hl3_eq : (nV (bitsToNat (false :: false :: l3')) : V) = mV (nV 4) (nV (bitsToNat l3')) := by
        simp only [bitsToNat]; rw [← mulV_numV 2, ← mulV_numV 2, ← mul4_eq_2_2 (nVN _)]
      refine ⟨hk', hltn, fun v' hv's => ?_⟩
      have hvN := regGetV_nat hk' hrs
      have hv'eq : v' = sV (regGetV k' rs) := suU hv's (sVS _); subst hv'eq
      apply regReachV_of_safe (regSetV_nat hk' hrs (sVN hvN))
      intro m t hm ht hmNE htNE
      rcases nCas m hm with hmz | ⟨m', hm'N, hm's⟩
      · exact False.elim (hmNE hmz)
      · have hmeq : m = sV m' := suU hm's (sVS m'); subst hmeq
        have ht1NE : ¬ Empty E (sV t) := fun h0 => h0 t ((sVS t t).mpr (Or.inr rfl))
        refine ⟨sV m', sV t, sVN hm'N, sVN ht, hmNE, ht1NE, ?_⟩
        obtain ⟨pre, post, hpreN, hpostN, hprelen, hsplit, hset⟩ := listSplitAt9 hk' rs hrs
        let v := regGetV k' rs
        have hrb_eq : regsBitsV (regs9ToList rs) t = regsBitsV (pre ++ v :: post) t := by rw [hsplit]
        have hrb'_eq : regsBitsV (regs9ToList (regSetV k' (sV v) rs)) (sV t) = regsBitsV (pre ++ sV v :: post) (sV t) := by rw [hset]
        rw [hrb_eq, hrb'_eq]
        have hrbN := regsBitsV_nat (listNat_append hpreN (listNat_cons hvN hpostN)) ht
        have hmrbN := markedRegsBitsV_nat hpreN hvN hpostN ht
        have hrb'N := regsBitsV_nat (listNat_append hpreN (listNat_cons (sVN hvN) hpostN)) (sVN ht)
        have hs0 := hrw0 (mV (p2V (sV m')) (regsBitsV (pre ++ v :: post) t)) (mVN (p2VN (sVN hm'N)) hrbN)
        have hg1 := gadget_fill_and_back (b := (popLeft l1).1) (aVN (nVN r1.length) hm'N) (nVN (bitsToNat (popLeft l1).2))
          (regsSuffixV_nat (listNat_append hpreN (listNat_cons hvN hpostN)) ht)
        have hs2a := hret2s (aV (oV (sV m')) (mV (p2V (sV m')) (regsBitsV (pre ++ v :: post) t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN))
        have hs2b := hrw2 (aV (oV (sV m')) (mV (p2V (sV m')) (regsBitsV (pre ++ v :: post) t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN))
        have hg2 := gadget_mark_reg (b := (popLeft l2).1) hk' hprelen (aVN (nVN r2.length) (sVN hm'N)) (nVN (bitsToNat (popLeft l2).2)) hvN ht hpreN hpostN
        have hs3a := hret3s (aV (oV (sV m')) (mV (p2V (sV m')) (markedRegsBitsV pre v post t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN))
        have hs3b := hrw3 (aV (oV (sV m')) (mV (p2V (sV m')) (markedRegsBitsV pre v post t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN))
        have hg3 := gadget_inc_reg (aVN (nVN r3.length) (sVN hm'N)) (nVN (bitsToNat l3')) hvN ht hpreN hpostN
        have hsf := hfin (sV m') (pre ++ sV v :: post) (sV t) (sVN hm'N) (listNat_append hpreN (listNat_cons (sVN hvN) hpostN)) (sVN ht)
        rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN (sVN hm'N)) hrbN, ← p2V_add (nVN 42) (sV m') (sVN hm'N),
          hr1_0, popLeft_bitVal l1, z0aV (mVN (p2VN (nVN _)) (mVN (p2VN (sVN hm'N)) hrbN)),
          ← mVa (p2VN (nVN _)) (p2VN (sVN hm'N)) hrbN, ← p2V_add (nVN _) (sV m') (sVN hm'N),
          aVs (nVN r1.length) hm'N] at hs0
        rw [bitVal_tape (popLeft l1).1 (List.replicate r1.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN)),
          bitsToNat_replicate_true, List.length_replicate, ← oV_num r1.length,
          oV_add (nVN r1.length) (sVN hm'N) hrbN, aVs (nVN r1.length) hm'N] at hs2a
        rw [hr2_1, popLeft_bitVal l2, oV_add (nVN r2.length) (sVN hm'N) hrbN] at hs2b
        rw [bitVal_tape (popLeft l2).1 (List.replicate r2.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN)),
          bitsToNat_replicate_true, List.length_replicate, ← oV_num r2.length,
          oV_add (nVN r2.length) (sVN hm'N) hmrbN] at hs3a
        rw [hr3_1, hl3_eq, oV_add (nVN r3.length) (sVN hm'N) hmrbN] at hs3b
        rw [bitVal_tape false (false :: List.replicate r3.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrb'N)),
          bitVal_tape false (List.replicate r3.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrb'N)),
          bitsToNat_replicate_true, List.length_replicate, ← oV_num r3.length,
          oV_add (nVN r3.length) (sVN hm'N) hrb'N] at hsf
        simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at hsf
        rw [← mul4_eq_2_2 (aVN (oVN (aVN (nVN r3.length) (sVN hm'N))) (mVN (p2VN (aVN (nVN r3.length) (sVN hm'N))) hrb'N))] at hsf
        exact (((((((hs0.trans hg1).trans hs2a).trans hs2b).trans hg2).trans hs3a).trans hs3b).trans hg3).trans hsf
    · split at h
      · cases hf1' : finishEraseBits 38 _ _ <;> cases hf2' : finishEraseBits 126 _ _ <;> rw [hf1', hf2'] at h <;> contradiction
      · contradiction
  · cases hg : runBits _ 150 q1 l1 r1 <;> rw [hg] at h; · contradiction
    rename_i resg; rcases resg with ⟨qg, lg, rg⟩; dsimp only at h
    split at h
    · cases hc : isOneBits lg && Nat.beq rg.length 42 <;> rw [hc] at h <;> contradiction
    · split at h
      · cases hfg : allFalse rg <;> rw [hfg] at h <;> dsimp only at h
        · cases h5 : runBits _ 150 7 lg rg <;> rw [h5] at h; · contradiction
          rename_i res5; rcases res5 with ⟨q5, l5, r5⟩; dsimp only at h
          cases hc : isOneBits l5 && Nat.beq r5.length 42 <;> rw [hc] at h <;> contradiction
        · cases h5 : returnTo74From2 _ _ <;> rw [h5] at h; · contradiction
          rename_i res5; rcases res5 with ⟨l5, r5⟩; dsimp only at h
          cases hc : isOneBits l5 && Nat.beq r5.length 42 <;> rw [hc] at h <;> contradiction
      · contradiction
private theorem decodeLBits_sound_dec (pref : List Bool) (k : Nat) (pnz pz : List Bool) (rs : R9 V)
    (hlen : pref.length = 42) (hrs : R9N E rs) (h : decodeLBits pref = .dec k pnz pz) :
    k < 9 ∧ pnz.length = 42 ∧ pz.length = 42 ∧
    (∀ v', Succ E v' (regGetV k rs) → RR E pref rs pnz (regSetV k v' rs)) ∧
    (Empty E (regGetV k rs) → RR E pref rs pz rs) := by
  unfold decodeLBits at h
  cases h0 : runBits isGadgetOrHalt 100 74 [true] pref with
  | none => rw [h0] at h; contradiction
  | some res1 =>
  rcases res1 with ⟨q1, l1, r1⟩; rw [h0] at h; dsimp only at h
  split at h; · contradiction
  split at h
  · rename_i _ hq34
    have hq34e := Nat.eq_of_beq_eq_true hq34; subst hq34e
    cases hf1 : allFalse r1 with
    | false => rw [hf1] at h; contradiction
    | true =>
    rw [hf1] at h; dsimp only at h
    cases hret2 : returnTo74From3 (popLeft l1).2 ((popLeft l1).1 :: List.replicate r1.length true) with
    | none => rw [hret2] at h; contradiction
    | some res20 =>
    rcases res20 with ⟨l2_0, r2_0⟩; rw [hret2] at h; dsimp only at h
    cases h2 : runBits (fun q => (regOfSkipState q).isSome) 100 74 l2_0 r2_0 with
    | none => rw [h2] at h; contradiction
    | some res2 =>
    rcases res2 with ⟨q2, l2, r2⟩; rw [h2] at h; dsimp only at h
    cases hreg : regOfSkipState q2 with
    | none => rw [hreg] at h; contradiction
    | some k' =>
    cases ht2 : allTrue r2 with
    | false => rw [hreg, ht2] at h; contradiction
    | true =>
    rw [hreg, ht2] at h; dsimp only at h
    obtain ⟨hk', hq2e⟩ := regOfSkipState_sound hreg; subst hq2e
    cases hret3 : returnTo74From3 (popLeft l2).2 ((popLeft l2).1 :: List.replicate r2.length true) with
    | none => rw [hret3] at h; contradiction
    | some res30 =>
    rcases res30 with ⟨l3_0, r3_0⟩; rw [hret3] at h; dsimp only at h
    cases h3 : runBits (fun q => Nat.beq q 60 || Nat.beq q 1) 100 74 l3_0 r3_0 with
    | none => rw [h3] at h; contradiction
    | some res3 =>
    rcases res3 with ⟨q3, l3, r3⟩; rw [h3] at h; dsimp only at h
    cases ht3 : allTrue r3 with
    | false => rw [ht3] at h; contradiction
    | true =>
    rw [ht3] at h; dsimp only at h
    cases l3 with
    | nil => contradiction
    | cons a l3a =>
    cases a with
    | true => contradiction
    | false =>
    cases l3a with
    | nil => contradiction
    | cons b l3' =>
    cases b with
    | true => contradiction
    | false =>
    dsimp only at h
    split at h
    · cases hf : finishEraseBits 38 _ _ <;> rw [hf] at h <;> contradiction
    · split at h
      · rename_i _ hq1
        have hq1e := Nat.eq_of_beq_eq_true hq1; subst hq1e
        cases hf1e : finishEraseBits 38 l3' (false :: false :: List.replicate r3.length true) with
        | none => rw [hf1e] at h; contradiction
        | some pnz' =>
        cases hf2e : finishEraseBits 126 (popLeft l3').2 ((popLeft l3').1 :: false :: true :: List.replicate r3.length true) with
        | none => rw [hf1e, hf2e] at h; contradiction
        | some pz' =>
        rw [hf1e, hf2e] at h; dsimp only at h
        injection h with h1e h2e h3e; subst h1e; subst h2e; subst h3e
        obtain ⟨_, hrw0⟩ := runBits_sound (V := V) _ 100 74 [true] pref 34 l1 r1 h0
        have hret2s := returnTo74From3_sound (V := V) _ _ l2_0 r2_0 hret2
        obtain ⟨_, hrw2⟩ := runBits_sound (V := V) _ 100 74 l2_0 r2_0 (regSkipState k') l2 r2 h2
        have hret3s := returnTo74From3_sound (V := V) _ _ l3_0 r3_0 hret3
        obtain ⟨_, hrw3⟩ := runBits_sound (V := V) _ 100 74 l3_0 r3_0 1 (false :: false :: l3') r3 h3
        obtain ⟨hltnz, hfinnz⟩ := finishEraseBits_sound (V := V) 38 l3' (false :: false :: List.replicate r3.length true) pnz' hf1e
        obtain ⟨hltz, hfinz⟩ := finishEraseBits_sound (V := V) 126 (popLeft l3').2 ((popLeft l3').1 :: false :: true :: List.replicate r3.length true) pz' hf2e
        have hr1_0 := allFalse_sound r1 hf1
        have hr2_1 : (nV (bitsToNat r2) : V) = oV (nV r2.length) := by rw [allTrue_sound r2 ht2, ← oV_num r2.length]
        have hr3_1 : (nV (bitsToNat r3) : V) = oV (nV r3.length) := by rw [allTrue_sound r3 ht3, ← oV_num r3.length]
        have hl3_eq : (nV (bitsToNat (false :: false :: l3')) : V) = mV (nV 4) (nV (bitsToNat l3')) := by
          simp only [bitsToNat]; rw [← mulV_numV 2, ← mulV_numV 2, ← mul4_eq_2_2 (nVN _)]
        refine ⟨hk', hltnz, hltz, ?_, ?_⟩
        · intro v' hv's
          have hvN := regGetV_nat hk' hrs
          have hv'N : NO E v' := by
            rcases nCas (regGetV k' rs) hvN with hz | ⟨p, hpN, hps⟩
            · exact False.elim (hz v' ((hv's v').mpr (Or.inr rfl)))
            · have hp_eq : v' = p := by
                rcases (hv's p).mp ((hps p).mpr (Or.inr rfl)) with hpv' | hpv'
                · rcases (hps v').mp ((hv's v').mpr (Or.inr rfl)) with hv'p | hv'p
                  · exact False.elim (mem_asymm hpv' hv'p)
                  · exact hv'p
                · exact hpv'.symm
              exact hp_eq ▸ hpN
          have hveq : regGetV k' rs = sV v' := suU hv's (sVS v')
          apply regReachV_of_safe (regSetV_nat hk' hrs hv'N)
          intro m t hm ht hmNE htNE
          rcases nCas m hm with hmz | ⟨m', hm'N, hm's⟩
          · exact False.elim (hmNE hmz)
          · have hmeq : m = sV m' := suU hm's (sVS m'); subst hmeq
            have hm1NE : ¬ Empty E (sV (sV m')) := fun h0 => h0 (sV m') ((sVS _ _).mpr (Or.inr rfl))
            refine ⟨sV (sV m'), t, sVN (sVN hm'N), ht, hm1NE, htNE, ?_⟩
            obtain ⟨pre, post, hpreN, hpostN, hprelen, hsplit, hset⟩ := listSplitAt9 hk' rs hrs
            rw [hveq] at hsplit
            have hrb_eq : regsBitsV (regs9ToList rs) t = regsBitsV (pre ++ sV v' :: post) t := by rw [hsplit]
            have hrb'_eq : regsBitsV (regs9ToList (regSetV k' v' rs)) t = regsBitsV (pre ++ v' :: post) t := by rw [hset]
            rw [hrb_eq, hrb'_eq]
            have hrbN := regsBitsV_nat (listNat_append hpreN (listNat_cons (sVN hv'N) hpostN)) ht
            have hmrbN := markedRegsBitsV_nat hpreN (sVN hv'N) hpostN ht
            have hrb'N := regsBitsV_nat (listNat_append hpreN (listNat_cons hv'N hpostN)) ht
            have hs0 := hrw0 (mV (p2V (sV m')) (regsBitsV (pre ++ sV v' :: post) t)) (mVN (p2VN (sVN hm'N)) hrbN)
            have hg1 := gadget_fill_and_back (b := (popLeft l1).1) (aVN (nVN r1.length) hm'N) (nVN (bitsToNat (popLeft l1).2))
              (regsSuffixV_nat (listNat_append hpreN (listNat_cons (sVN hv'N) hpostN)) ht)
            have hs2a := hret2s (aV (oV (sV m')) (mV (p2V (sV m')) (regsBitsV (pre ++ sV v' :: post) t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN))
            have hs2b := hrw2 (aV (oV (sV m')) (mV (p2V (sV m')) (regsBitsV (pre ++ sV v' :: post) t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN))
            have hg2 := gadget_mark_reg (b := (popLeft l2).1) hk' hprelen (aVN (nVN r2.length) (sVN hm'N)) (nVN (bitsToNat (popLeft l2).2)) (sVN hv'N) ht hpreN hpostN
            have hs3a := hret3s (aV (oV (sV m')) (mV (p2V (sV m')) (markedRegsBitsV pre (sV v') post t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN))
            have hs3b := hrw3 (aV (oV (sV m')) (mV (p2V (sV m')) (markedRegsBitsV pre (sV v') post t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN))
            have hg4 := gadget_dec_reg_nz (aVN (nVN r3.length) (sVN hm'N)) (nVN (bitsToNat l3')) hv'N ht hpreN hpostN
            have hsf := hfinnz (sV (sV m')) (pre ++ v' :: post) t (sVN (sVN hm'N)) (listNat_append hpreN (listNat_cons hv'N hpostN)) ht
            rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN (sVN hm'N)) hrbN, ← p2V_add (nVN 42) (sV m') (sVN hm'N),
              hr1_0, popLeft_bitVal l1, z0aV (mVN (p2VN (nVN _)) (mVN (p2VN (sVN hm'N)) hrbN)),
              ← mVa (p2VN (nVN _)) (p2VN (sVN hm'N)) hrbN, ← p2V_add (nVN _) (sV m') (sVN hm'N),
              aVs (nVN r1.length) hm'N] at hs0
            rw [bitVal_tape (popLeft l1).1 (List.replicate r1.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN)),
              bitsToNat_replicate_true, List.length_replicate, ← oV_num r1.length,
              oV_add (nVN r1.length) (sVN hm'N) hrbN, aVs (nVN r1.length) hm'N] at hs2a
            rw [hr2_1, popLeft_bitVal l2, oV_add (nVN r2.length) (sVN hm'N) hrbN] at hs2b
            rw [bitVal_tape (popLeft l2).1 (List.replicate r2.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN)),
              bitsToNat_replicate_true, List.length_replicate, ← oV_num r2.length,
              oV_add (nVN r2.length) (sVN hm'N) hmrbN] at hs3a
            rw [hr3_1, hl3_eq, oV_add (nVN r3.length) (sVN hm'N) hmrbN] at hs3b
            rw [bitVal_tape false (false :: List.replicate r3.length true) _ (aVN (oVN (sVN (sVN hm'N))) (mVN (p2VN (sVN (sVN hm'N))) hrb'N)),
              bitVal_tape false (List.replicate r3.length true) _ (aVN (oVN (sVN (sVN hm'N))) (mVN (p2VN (sVN (sVN hm'N))) hrb'N)),
              bitsToNat_replicate_true, List.length_replicate, ← oV_num r3.length,
              oV_add (nVN r3.length) (sVN (sVN hm'N)) hrb'N, aVs (nVN r3.length) (sVN hm'N)] at hsf
            simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at hsf
            rw [← mul4_eq_2_2 (aVN (oVN (sVN (aVN (nVN r3.length) (sVN hm'N)))) (mVN (p2VN (sVN (aVN (nVN r3.length) (sVN hm'N)))) hrb'N))] at hsf
            exact (((((((hs0.trans hg1).trans hs2a).trans hs2b).trans hg2).trans hs3a).trans hs3b).trans hg4).trans hsf
        · intro hzr
          have hzeq : regGetV k' rs = zV := emU hzr zE
          apply regReachV_of_safe hrs
          intro m t hm ht hmNE htNE
          rcases nCas m hm with hmz | ⟨m', hm'N, hm's⟩
          · exact False.elim (hmNE hmz)
          · have hmeq : m = sV m' := suU hm's (sVS m'); subst hmeq
            refine ⟨sV m', t, sVN hm'N, ht, hmNE, htNE, ?_⟩
            obtain ⟨pre, post, hpreN, hpostN, hprelen, hsplit, _⟩ := listSplitAt9 hk' rs hrs
            rw [hzeq] at hsplit
            have hrb_eq : regsBitsV (regs9ToList rs) t = regsBitsV (pre ++ zV :: post) t := by rw [hsplit]
            rw [hrb_eq]
            have hrbN := regsBitsV_nat (listNat_append hpreN (listNat_cons zN hpostN)) ht
            have hmrbN := markedRegsBitsV_nat hpreN zN hpostN ht
            have hs0 := hrw0 (mV (p2V (sV m')) (regsBitsV (pre ++ zV :: post) t)) (mVN (p2VN (sVN hm'N)) hrbN)
            have hg1 := gadget_fill_and_back (b := (popLeft l1).1) (aVN (nVN r1.length) hm'N) (nVN (bitsToNat (popLeft l1).2))
              (regsSuffixV_nat (listNat_append hpreN (listNat_cons zN hpostN)) ht)
            have hs2a := hret2s (aV (oV (sV m')) (mV (p2V (sV m')) (regsBitsV (pre ++ zV :: post) t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN))
            have hs2b := hrw2 (aV (oV (sV m')) (mV (p2V (sV m')) (regsBitsV (pre ++ zV :: post) t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN))
            have hg2 := gadget_mark_reg (b := (popLeft l2).1) hk' hprelen (aVN (nVN r2.length) (sVN hm'N)) (nVN (bitsToNat (popLeft l2).2)) zN ht hpreN hpostN
            have hs3a := hret3s (aV (oV (sV m')) (mV (p2V (sV m')) (markedRegsBitsV pre zV post t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN))
            have hs3b := hrw3 (aV (oV (sV m')) (mV (p2V (sV m')) (markedRegsBitsV pre zV post t))) (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN))
            have hg5 := gadget_dec_reg_z (b := (popLeft l3').1) (aVN (nVN r3.length) (sVN hm'N)) (nVN (bitsToNat (popLeft l3').2)) ht htNE hpreN hpostN
            have hsf := hfinz (sV m') (pre ++ zV :: post) t (sVN hm'N) (listNat_append hpreN (listNat_cons zN hpostN)) ht
            rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN (sVN hm'N)) hrbN, ← p2V_add (nVN 42) (sV m') (sVN hm'N),
              hr1_0, popLeft_bitVal l1, z0aV (mVN (p2VN (nVN _)) (mVN (p2VN (sVN hm'N)) hrbN)),
              ← mVa (p2VN (nVN _)) (p2VN (sVN hm'N)) hrbN, ← p2V_add (nVN _) (sV m') (sVN hm'N),
              aVs (nVN r1.length) hm'N] at hs0
            rw [bitVal_tape (popLeft l1).1 (List.replicate r1.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN)),
              bitsToNat_replicate_true, List.length_replicate, ← oV_num r1.length,
              oV_add (nVN r1.length) (sVN hm'N) hrbN, aVs (nVN r1.length) hm'N] at hs2a
            rw [hr2_1, popLeft_bitVal l2, oV_add (nVN r2.length) (sVN hm'N) hrbN] at hs2b
            rw [bitVal_tape (popLeft l2).1 (List.replicate r2.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hmrbN)),
              bitsToNat_replicate_true, List.length_replicate, ← oV_num r2.length,
              oV_add (nVN r2.length) (sVN hm'N) hmrbN] at hs3a
            rw [hr3_1, hl3_eq, popLeft_bitVal l3', oV_add (nVN r3.length) (sVN hm'N) hmrbN] at hs3b
            rw [bitVal_tape (popLeft l3').1 (false :: true :: List.replicate r3.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN)),
              bitVal_tape false (true :: List.replicate r3.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN)),
              bitVal_tape true (List.replicate r3.length true) _ (aVN (oVN (sVN hm'N)) (mVN (p2VN (sVN hm'N)) hrbN)),
              bitsToNat_replicate_true, List.length_replicate, ← oV_num r3.length,
              oV_add (nVN r3.length) (sVN hm'N) hrbN] at hsf
            have hsf_eq : bitVal (popLeft l3').1 (bitVal false (bitVal true (aV (oV (aV (nV r3.length) (sV m'))) (mV (p2V (aV (nV r3.length) (sV m'))) (regsBitsV (pre ++ zV :: post) t))))) =
                bitVal (popLeft l3').1 (mV (nV 2) (aV (oV (sV (aV (nV r3.length) (sV m')))) (mV (p2V (sV (aV (nV r3.length) (sV m')))) (regsBitsV (pre ++ zV :: post) t)))) := by
              simp only [bitVal, Bool.false_eq_true, ↓reduceIte, oV_succ_mul (aVN (nVN r3.length) (sVN hm'N)) hrbN]
            rw [hsf_eq] at hsf
            exact (((((((hs0.trans hg1).trans hs2a).trans hs2b).trans hg2).trans hs3a).trans hs3b).trans hg5).trans hsf
      · contradiction
  · cases hg : runBits _ 150 q1 l1 r1 <;> rw [hg] at h; · contradiction
    rename_i resg; rcases resg with ⟨qg, lg, rg⟩; dsimp only at h
    split at h
    · cases hc : isOneBits lg && Nat.beq rg.length 42 <;> rw [hc] at h <;> contradiction
    · split at h
      · cases hfg : allFalse rg <;> rw [hfg] at h <;> dsimp only at h
        · cases h5 : runBits _ 150 7 lg rg <;> rw [h5] at h; · contradiction
          rename_i res5; rcases res5 with ⟨q5, l5, r5⟩; dsimp only at h
          cases hc : isOneBits l5 && Nat.beq r5.length 42 <;> rw [hc] at h <;> contradiction
        · cases h5 : returnTo74From2 _ _ <;> rw [h5] at h; · contradiction
          rename_i res5; rcases res5 with ⟨l5, r5⟩; dsimp only at h
          cases hc : isOneBits l5 && Nat.beq r5.length 42 <;> rw [hc] at h <;> contradiction
      · contradiction
private theorem decodeLBits_sound_halt (pref : List Bool) (rs : R9 V)
    (hlen : pref.length = 42) (hrs : R9N E rs) (h : decodeLBits pref = .halt) :
    RegHaltsV E pref rs := by
  unfold decodeLBits at h
  cases h0 : runBits isGadgetOrHalt 100 74 [true] pref with
  | none => rw [h0] at h; contradiction
  | some res1 =>
  rcases res1 with ⟨q1, l1, r1⟩; rw [h0] at h; dsimp only at h
  split at h
  · rename_i hge
    have hq1 : 207 ≤ q1 := Nat.ble_eq.mp hge
    obtain ⟨_, hrw0⟩ := runBits_sound (V := V) isGadgetOrHalt 100 74 [true] pref q1 l1 r1 h0
    intro m t code _ _ hfc
    obtain ⟨hm, ht, _, hcc⟩ := frameCodeV_iff.mp hfc
    have hrbN := regsBitsV_nat (regs9ToList_nat hrs) ht
    have hs0 := hrw0 (mV (p2V m) (regsBitsV (regs9ToList rs) t)) (mVN (p2VN hm) hrbN)
    rw [hlen, show bitsToNat [true] = 1 from rfl, ← mVa (p2VN (nVN 42)) (p2VN hm) hrbN, ← p2V_add (nVN 42) m hm] at hs0
    obtain ⟨c', hc', hir⟩ := hs0 (nVN 1) (aVN (nVN _) (mVN (p2VN (aVN (nVN 42) hm)) hrbN)) code hcc
    exact ⟨c', ⟨nV q1, nV (bitsToNat l1), aV (nV (bitsToNat r1)) (mV (p2V (nV r1.length)) (mV (p2V m) (regsBitsV (regs9ToList rs) t)))⟩,
      hir, hc', ⟨nVN q1, nVN _, aVN (nVN _) (mVN (p2VN (nVN _)) (mVN (p2VN hm) hrbN))⟩, terminal_of_ge_207 hq1 _ _⟩
  · split at h
    · cases hf1 : allFalse r1 <;> rw [hf1] at h; · contradiction
      dsimp only at h
      cases hret2 : returnTo74From3 _ _ <;> rw [hret2] at h; · contradiction
      rename_i res20; rcases res20 with ⟨l2_0, r2_0⟩; dsimp only at h
      cases h2 : runBits _ 100 74 l2_0 r2_0 <;> rw [h2] at h; · contradiction
      rename_i res2; rcases res2 with ⟨q2, l2, r2⟩; dsimp only at h
      cases hreg : regOfSkipState q2 <;> cases ht2 : allTrue r2 <;> rw [hreg, ht2] at h <;> try contradiction
      dsimp only at h
      cases hret3 : returnTo74From3 _ _ <;> rw [hret3] at h; · contradiction
      rename_i res30; rcases res30 with ⟨l3_0, r3_0⟩; dsimp only at h
      cases h3 : runBits _ 100 74 l3_0 r3_0 <;> rw [h3] at h; · contradiction
      rename_i res3; rcases res3 with ⟨q3, l3, r3⟩; dsimp only at h
      cases ht3 : allTrue r3 <;> rw [ht3] at h; · contradiction
      dsimp only at h
      cases l3 with
      | nil => contradiction
      | cons a l3a =>
        cases a <;> try contradiction
        cases l3a with
        | nil => contradiction
        | cons b l3' =>
          cases b <;> try contradiction
          dsimp only at h
          split at h
          · cases hf : finishEraseBits 38 _ _ <;> rw [hf] at h <;> contradiction
          · split at h
            · cases hf1' : finishEraseBits 38 _ _ <;> cases hf2' : finishEraseBits 126 _ _ <;> rw [hf1', hf2'] at h <;> contradiction
            · contradiction
    · cases hg : runBits _ 150 q1 l1 r1 <;> rw [hg] at h; · contradiction
      rename_i resg; rcases resg with ⟨qg, lg, rg⟩; dsimp only at h
      split at h
      · cases hc : isOneBits lg && Nat.beq rg.length 42 <;> rw [hc] at h <;> contradiction
      · split at h
        · cases hfg : allFalse rg <;> rw [hfg] at h <;> dsimp only at h
          · cases h5 : runBits _ 150 7 lg rg <;> rw [h5] at h; · contradiction
            rename_i res5; rcases res5 with ⟨q5, l5, r5⟩; dsimp only at h
            cases hc : isOneBits l5 && Nat.beq r5.length 42 <;> rw [hc] at h <;> contradiction
          · cases h5 : returnTo74From2 _ _ <;> rw [h5] at h; · contradiction
            rename_i res5; rcases res5 with ⟨l5, r5⟩; dsimp only at h
            cases hc : isOneBits l5 && Nat.beq r5.length 42 <;> rw [hc] at h <;> contradiction
        · contradiction
private theorem internal_tm_decode_sound_main : InternalRegMachine E :=
  fun pref rs hlen hrs =>
    ⟨fun pn h => decodeLBits_sound_goto pref pn rs hlen hrs h,
     fun k pn h => decodeLBits_sound_inc pref k pn rs hlen hrs h,
     fun k pnz pz h => decodeLBits_sound_dec pref k pnz pz rs hlen hrs h,
     fun h => decodeLBits_sound_halt pref rs hlen hrs h⟩
end ZFModel
end SolInternalTMDecodeFromScans
theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      PalomarZF207TMGadgets.InternalScanBundle E →
      PalomarZF207InternalRM.InternalRegMachine E :=
  fun _ _ hNE hM hSB => @SolInternalTMDecodeFromScans.internal_tm_decode_sound_main _ _ ⟨hM, hNE, hSB⟩
