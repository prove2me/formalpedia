-- Prove2me | solution 1 for AesGcmDebianAll.ghashWord_pmull_of_gcmOk
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-02T10:55:44.689621+00:00
-- url     : https://prove2.me/submissions/2c32d7b2-88b6-4240-8ced-6c7681a0412b

import Definitions.hex_57.hex_76.Def_AesGcmDebianAll_GhashWordWitness

/-!
# `AesGcmDebianAll.ghashWord_pmull_of_gcmOk` is false

The statement bounds no context address. Every precondition of the sixteen `gcm128` contracts in
`GcmOk` owns the 448 context bytes at `ctx` under `UserSpace.Spec.within`, so it forces
`ctx < 2^48`. Adding to a representation `Rep` with `GcmOk Rep` the junk states
`cfg.pmull = false ∧ 2^48 ≤ ctx ∧ mres ≡ |C| (mod 16)` keeps `GcmOk` (`gcmOk_junk`): the
preconditions are unchanged on heaps below `2^48`, the postconditions only get weaker, `MresOk`
holds by the junk's `mres` clause and `ViewStep` only concerns `bulkCfg`, whose `pmull` is `true`.
A junk state at `ctx = 2^60` with `pmull = false` then meets every hypothesis of the statement.
-/

set_option autoImplicit false

namespace AesGcmGhwDisproof

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebianAll.GhashWordWitness

/-! ## Heaps below `2^48` -/

theorem heapOk_left {h₁ h₂ : Heap} (h : UserSpace.HeapOk (h₁.union h₂)) : UserSpace.HeapOk h₁ := by
  intro a ha
  apply h a
  rcases ha with ha | ha
  · left
    simp only [Heap.union]
    cases e : h₁.phys a with
    | none => rw [e] at ha; cases ha
    | some c => rfl
  · right; simp [Heap.union, ha]

theorem heapOk_right {h₁ h₂ : Heap} (h : UserSpace.HeapOk (h₁.union h₂)) : UserSpace.HeapOk h₂ := by
  intro a ha
  apply h a
  rcases ha with ha | ha
  · left
    simp only [Heap.union]
    cases e : h₁.phys a with
    | none => exact ha
    | some c => rfl
  · right; simp [Heap.union, ha]

theorem addr_of_bytes {c : BitVec 64} {cb : List (BitVec 8)} {h : Heap} (hok : UserSpace.HeapOk h)
    (hh : (c ↦ₛ cb).holds h) (hne : cb ≠ []) : c.toNat < 2 ^ 48 := by
  cases cb with
  | nil => exact absurd rfl hne
  | cons b bs =>
    obtain ⟨h₁, h₂, -, rfl, h1, -⟩ := hh
    have e : h₁ = Heap.singleton c b := h1
    have := heapOk_left hok c (Or.inl (by rw [e]; simp [Heap.singleton]))
    exact this

/-! ## Entailments: below `2^48` (`PLe`) and plain (`ELe`) -/

/-- `P` entails `Q` on heaps below `2^48`. -/
def PLe (P Q : SepProp) : Prop := ∀ h : Heap, UserSpace.HeapOk h → P.holds h → Q.holds h

/-- `P` entails `Q`. -/
def ELe (P Q : SepProp) : Prop := ∀ h : Heap, P.holds h → Q.holds h

theorem PLe.refl (P : SepProp) : PLe P P := fun _ _ h => h

theorem PLe.sep {P P' Q Q' : SepProp} (hp : PLe P P') (hq : PLe Q Q') : PLe (P ∗ Q) (P' ∗ Q') := by
  rintro h hok ⟨h₁, h₂, hd, rfl, h1, h2⟩
  exact ⟨h₁, h₂, hd, rfl, hp _ (heapOk_left hok) h1, hq _ (heapOk_right hok) h2⟩

theorem ELe.refl (P : SepProp) : ELe P P := fun _ h => h

theorem ELe.sep {P P' Q Q' : SepProp} (hp : ELe P P') (hq : ELe Q Q') : ELe (P ∗ Q) (P' ∗ Q') := by
  rintro h ⟨h₁, h₂, hd, rfl, h1, h2⟩
  exact ⟨h₁, h₂, hd, rfl, hp _ h1, hq _ h2⟩

/-! ## The junk extension of a representation -/

/-- `R` with junk states: for `pmull = false`, a context at or above `2^48` whose `mres` agrees with
the message length modulo 16. -/
def junkRep (R : GcmRep) : GcmRep := fun cfg pl ctx ks cb st =>
  R cfg pl ctx ks cb st ∨
    (cfg.pmull = false ∧ 2 ^ 48 ≤ ctx.toNat ∧ AesGcmDebian.uAt 4 cb 376 % 16 = (st.ct.getD []).length % 16)

theorem junk_low {R : GcmRep} {cfg : GcmCfg} {pl : Placement} {ctx ks : BitVec 64}
    {cb : List (BitVec 8)} {st : AesGcmDebian.GcmAbs} (hc : ctx.toNat < 2 ^ 48)
    (h : junkRep R cfg pl ctx ks cb st) : R cfg pl ctx ks cb st := by
  rcases h with h | ⟨-, h, -⟩
  · exact h
  · omega

theorem ne_nil_of_len {cb : List (BitVec 8)} (h : cb.length = 448) : cb ≠ [] := by
  rintro rfl; cases h

theorem gcmCtx_pre (R : GcmRep) (cfg : GcmCfg) (pl : Placement) (c ks : BitVec 64) (st : AesGcmDebian.GcmAbs) :
    PLe (gcmCtx (junkRep R) cfg pl c ks st) (gcmCtx R cfg pl c ks st) := by
  rintro h hok ⟨cb, h₁, h₂, hd, rfl, ⟨e1, hl, hr⟩, h2⟩
  have hc := addr_of_bytes (heapOk_right hok) h2 (ne_nil_of_len hl)
  exact ⟨cb, h₁, h₂, hd, rfl, ⟨e1, hl, junk_low hc hr⟩, h2⟩

theorem direct_pre (R : GcmRep) (cfg : GcmCfg) (pl : Placement) (c ks : BitVec 64)
    (cb : List (BitVec 8)) (st : AesGcmDebian.GcmAbs) (Z : Prop) (F : SepProp) :
    PLe (⌜cb.length = 448 ∧ junkRep R cfg pl c ks cb st ∧ Z⌝ ∗ ((c ↦ₛ cb) ∗ F))
      (⌜cb.length = 448 ∧ R cfg pl c ks cb st ∧ Z⌝ ∗ ((c ↦ₛ cb) ∗ F)) := by
  rintro h hok ⟨h₁, h₂, hd, rfl, ⟨e1, hl, hr, hz⟩, h2⟩
  obtain ⟨h₃, h₄, hd', rfl, h3, h4⟩ := h2
  have hc := addr_of_bytes (heapOk_left (heapOk_right hok)) h3 (ne_nil_of_len hl)
  exact ⟨h₁, _, hd, rfl, ⟨e1, hl, junk_low hc hr, hz⟩, ⟨h₃, h₄, hd', rfl, h3, h4⟩⟩

theorem gcmCtx_post (R : GcmRep) (cfg : GcmCfg) (pl : Placement) (c ks : BitVec 64) (st : AesGcmDebian.GcmAbs) :
    ELe (gcmCtx R cfg pl c ks st) (gcmCtx (junkRep R) cfg pl c ks st) := by
  rintro h ⟨cb, h₁, h₂, hd, rfl, ⟨e1, hl, hr⟩, h2⟩
  exact ⟨cb, h₁, h₂, hd, rfl, ⟨e1, hl, Or.inl hr⟩, h2⟩

theorem gcmCtxV_post (R : GcmRep) (cfg : GcmCfg) (pl : Placement) (c ks : BitVec 64)
    (key iv A C : List (BitVec 8)) :
    ELe (gcmCtxV R cfg pl c ks key iv A C) (gcmCtxV (junkRep R) cfg pl c ks key iv A C) := by
  rintro h ⟨cb, h₁, h₂, hd, rfl, ⟨e1, hl, hr, hv⟩, h2⟩
  exact ⟨cb, h₁, h₂, hd, rfl, ⟨e1, hl, Or.inl hr, hv⟩, h2⟩

/-! ## Monotonicity of the judgments -/

theorem sat_mono {P Q R : SepProp} {m : Memory} (hpq : ∀ h, P.holds h → Q.holds h)
    (hs : m ⊨ P ∗ R) : m ⊨ Q ∗ R := by
  obtain ⟨h, ⟨h₁, h₂, hd, rfl, h1, h2⟩, hm⟩ := hs
  exact ⟨_, ⟨h₁, h₂, hd, rfl, hpq _ h1, h2⟩, hm⟩

theorem sub_mono {E : V2.Ext} {cpu : V2.Cpu} {prog : Program} {pc : BitVec 64} {α : Type}
    {S T : Spec α}
    (hpre : ∀ x s0 h, (T.pre x s0).holds h → (S.pre x s0).holds h)
    (hpost : ∀ x s0 sf h, (S.post x s0 sf).holds h → (T.post x s0 sf).holds h)
    (h1 : S.onPanic = T.onPanic) (h2 : S.onExit = T.onExit) (h3 : S.onOom = T.onOom)
    (hS : V2.subroutine_ok E cpu prog pc S) : V2.subroutine_ok E cpu prog pc T := by
  intro x R s0 hpc hst hp hsp hcode
  obtain ⟨sf, hsteps, hout⟩ := hS x R s0 hpc hst (sat_mono (hpre x s0) hp) hsp hcode
  refine ⟨sf, hsteps, ?_⟩
  unfold SubroutineOutcome at hout ⊢
  rw [← h1, ← h2, ← h3]
  rcases hout with ⟨a, b, c⟩ | o
  · exact Or.inl ⟨a, b, sat_mono (hpost x s0 sf) c⟩
  · exact Or.inr o

theorem publicOk_mono {α : Type} {f : String} {S T : V2.Cpu → Placement → Spec α}
    (hpre : ∀ cpu pl x s0 (_sf : State), PLe ((T cpu pl).pre x s0) ((S cpu pl).pre x s0))
    (hpost : ∀ cpu pl x s0 sf, ELe ((S cpu pl).post x s0 sf) ((T cpu pl).post x s0 sf))
    (h1 : ∀ cpu pl, (S cpu pl).onPanic = (T cpu pl).onPanic)
    (h2 : ∀ cpu pl, (S cpu pl).onExit = (T cpu pl).onExit)
    (h3 : ∀ cpu pl, (S cpu pl).onOom = (T cpu pl).onOom)
    (hS : publicOk f S) : publicOk f T := by
  refine ⟨hS.1, hS.2.1, fun cpu pl ex hen => ?_⟩
  refine sub_mono (S := UserSpace.Spec.within (withData pl (S cpu pl)))
    (T := UserSpace.Spec.within (withData pl (T cpu pl))) ?_ ?_ (h1 cpu pl) (h2 cpu pl) (h3 cpu pl)
    (hS.2.2 cpu pl ex hen)
  · rintro x s0 h ⟨hh, hok⟩
    exact ⟨PLe.sep (hpre cpu pl x s0 s0) (PLe.refl _) h hok hh, hok⟩
  · intro x s0 sf h hh
    exact ELe.sep (hpost cpu pl x s0 sf) (ELe.refl _) h hh

/-! ## `GcmOk` survives the junk -/

theorem gcmOk_junk {R : GcmRep} (hR : GcmOk R) : GcmOk (junkRep R) := by
  have mono : ∀ {α : Type} {f : String} {S T : V2.Cpu → Placement → Spec α}, publicOk f S →
      (∀ cpu pl x s0 (_sf : State), PLe ((T cpu pl).pre x s0) ((S cpu pl).pre x s0)) →
      (∀ cpu pl x s0 sf, ELe ((S cpu pl).post x s0 sf) ((T cpu pl).post x s0 sf)) →
      (∀ cpu pl, (S cpu pl).onPanic = (T cpu pl).onPanic) →
      (∀ cpu pl, (S cpu pl).onExit = (T cpu pl).onExit) →
      (∀ cpu pl, (S cpu pl).onOom = (T cpu pl).onOom) → publicOk f T :=
    fun hS a b c d e => publicOk_mono a b c d e hS
  obtain ⟨hm, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hR
  refine ⟨?_, ?_,
    mono h1 ?_ ?_ ?_ ?_ ?_, mono h2 ?_ ?_ ?_ ?_ ?_, mono h3 ?_ ?_ ?_ ?_ ?_,
    mono h4 ?_ ?_ ?_ ?_ ?_, mono h5 ?_ ?_ ?_ ?_ ?_, mono h6 ?_ ?_ ?_ ?_ ?_,
    mono h7 ?_ ?_ ?_ ?_ ?_, mono h8 ?_ ?_ ?_ ?_ ?_, mono h9 ?_ ?_ ?_ ?_ ?_,
    mono h10 ?_ ?_ ?_ ?_ ?_, mono h11 ?_ ?_ ?_ ?_ ?_, mono h12 ?_ ?_ ?_ ?_ ?_,
    mono h13 ?_ ?_ ?_ ?_ ?_, mono h14 ?_ ?_ ?_ ?_ ?_, mono h15 ?_ ?_ ?_ ?_ ?_,
    mono h16 ?_ ?_ ?_ ?_ ?_⟩
  · intro cfg pl ctx ks cb key iv A ct h
    rcases h with h | ⟨-, -, h⟩
    · exact hm _ _ _ _ _ _ _ _ _ h
    · exact h
  · intro pl ctx ks cb cb' key iv A C C' l1 l2 h hv1 hv2 hsame
    rcases h with h | ⟨hp, -⟩
    · exact Or.inl (hv _ _ _ _ _ _ _ _ _ _ l1 l2 h hv1 hv2 hsame)
    · cases hp
  all_goals
    first
    | exact fun _ _ => rfl
    | skip
  all_goals
    intro _ _ x _ _
    repeat (obtain ⟨_, x⟩ : _ × _ := x)
    repeat' first
      | exact gcmCtx_pre _ _ _ _ _ _
      | exact direct_pre _ _ _ _ _ _ _ _ _
      | exact PLe.refl _
      | apply PLe.sep
      | exact gcmCtx_post _ _ _ _ _ _
      | exact gcmCtxV_post _ _ _ _ _ _ _ _ _
      | exact ELe.refl _
      | apply ELe.sep

/-! ## The counterexample -/

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (i j : Nat)
    (h : ∀ k, k < n → a.getD (i + k) 0 = b.getD (j + k) 0) :
    AesGcmDebian.uAt n a i = AesGcmDebian.uAt n b j := by
  unfold AesGcmDebian.uAt
  suffices ∀ l : List Nat, (∀ k ∈ l, k < n) →
      l.foldr (fun i_1 acc => acc * 256 + (a.getD (i + i_1) 0).toNat) 0 =
      l.foldr (fun i_1 acc => acc * 256 + (b.getD (j + i_1) 0).toNat) 0 from
    this _ (fun k hk => List.mem_range.mp hk)
  intro l hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)), h x (hl x (by simp))]

theorem uAt_leBytes (v : BitVec 64) (pre post : List (BitVec 8)) :
    AesGcmDebian.uAt 8 (pre ++ (AesGcmDebian.leBytes 8 v ++ post)) pre.length = v.toNat := by
  have : AesGcmDebian.uAt 8 (pre ++ (AesGcmDebian.leBytes 8 v ++ post)) pre.length = AesGcmDebian.uAt 8 (AesGcmDebian.leBytes 8 v) 0 := by
    apply uAt_congr
    intro k hk
    have hl : (AesGcmDebian.leBytes 8 v).length = 8 := by simp [AesGcmDebian.leBytes]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), Nat.zero_add]
  rw [this]
  simp only [AesGcmDebian.uAt, AesGcmDebian.leBytes, List.range, List.range.loop, List.foldr_cons, List.foldr_nil, List.map_cons,
    List.map_nil, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- 16 zero bytes. -/
def key0 : List (BitVec 8) := List.replicate 16 0

/-- A key schedule of `key0` in the format of `KeySchedOk`. -/
def kb0 : List (BitVec 8) :=
  AesGcmDebian.Fips197.expandedKey key0 ++ List.replicate 64 0 ++
    AesGcmDebian.leBytes 4 (BitVec.ofNat 32 10)

set_option maxRecDepth 100000 in
theorem keyOk0 : KeyOk .v8 key0 kb0 := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩ <;> decide +kernel

theorem envOk0 : ∃ ex, EnvOk witnessPl ex := by
  obtain ⟨_, _, _, _, h, -⟩ := Classical.choose_spec (Classical.choose_spec (exists_placement_hooks ⟨0, 0, 0⟩))
  exact ⟨_, h⟩

end AesGcmGhwDisproof

open AesGcmDebianAll AesGcmDebianAll.GhashWordWitness AesGcmGhwDisproof in
theorem solution : ¬ (∀ (Rep : GcmRep), GcmOk Rep → ∀ (cfg : GcmCfg) (pl : Arm64.Obj.Placement)
    (ctx ks : BitVec 64) (cb : List (BitVec 8)) (key iv A : List (BitVec 8))
    (ct : Option (List (BitVec 8))) (kb : List (BitVec 8)),
    (∃ ex, EnvOk pl ex) →
    Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩ → cb.length = 448 → KeyOk cfg.impl key kb →
    (ct.getD []).length + 64 ≤ 2 ^ 36 - 32 →
    AesGcmDebian.uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat →
    cfg.pmull = true) := by
  intro H
  have hR : GcmOk witnessRep := Classical.choose_spec exists_gcmOk
  let pre : List (BitVec 8) := List.replicate 360 0
  let cb : List (BitVec 8) := pre ++ (AesGcmDebian.leBytes 8
    (opensslDebianAesGcmAllLib.fnAddr witnessPl "gcm_ghash_v8") ++ List.replicate 80 0)
  let C : List (BitVec 8) := List.replicate (AesGcmDebian.uAt 4 cb 376 % 16) 0
  have hpre : pre.length = 360 := List.length_replicate
  have hlen : cb.length = 448 := by
    simp only [cb, List.length_append, hpre, List.length_replicate, AesGcmDebian.leBytes,
      List.length_map, List.length_range]
  have hC : C.length < 16 := by simp only [C, List.length_replicate]; omega
  have hu : AesGcmDebian.uAt 8 cb 360 =
      (opensslDebianAesGcmAllLib.fnAddr witnessPl "gcm_ghash_v8").toNat := by
    have := uAt_leBytes (opensslDebianAesGcmAllLib.fnAddr witnessPl "gcm_ghash_v8") pre
      (List.replicate 80 0)
    rw [hpre] at this
    exact this
  have hrep : junkRep witnessRep ⟨.v8, false⟩ witnessPl (BitVec.ofNat 64 (2 ^ 60)) 0 cb
      ⟨key0, some [], [], some C⟩ := by
    refine Or.inr ⟨rfl, by decide, ?_⟩
    have e : ((some C).getD []).length = AesGcmDebian.uAt 4 cb 376 % 16 := by
      simp only [Option.getD_some, C, List.length_replicate]
    dsimp only
    rw [e, Nat.mod_mod]
  have := H (junkRep witnessRep) (gcmOk_junk hR) ⟨.v8, false⟩ witnessPl (BitVec.ofNat 64 (2 ^ 60)) 0
    cb key0 [] [] (some C) kb0 envOk0 hrep hlen keyOk0 (by simp only [Option.getD_some]; omega) hu
  cases this
