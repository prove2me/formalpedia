-- Prove2me | solution 1 for CPT2.core_pt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:20:42.788488+00:00
-- url     : https://prove2.me/submissions/d1c5fa0a-31c6-4add-8d9d-b1656f604f29

import Definitions.hex_83.hex_3c.Def_CPT2_Core
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Theorems.hex_14.hex_d1.Thm_ProperEqExtensive_PPADRed_ratRound_polytime

section
namespace CPT2.PT1
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Encoding (encRat)
def small (b : ℕ) (q : ℚ) : Prop := |q| ≤ 2 ^ b ∧ (q.den : ℚ) ≤ 2 ^ b
theorem encRat_length (q : ℚ) : (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have h : ∀ n, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h, h2]
  ring
theorem small_len {b : ℕ} {q : ℚ} (h : small b q) : (encRat q).length ≤ 5 * b + 6 := by
  obtain ⟨h1, h2⟩ := h
  have hden : q.den ≤ 2 ^ b := by exact_mod_cast h2
  have hnum : q.num.natAbs ≤ 2 ^ b * 2 ^ b := by
    have e : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
      simp
    have : (q.num.natAbs : ℚ) ≤ 2 ^ b * 2 ^ b := by
      rw [e]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast this
  have s1 : q.den.size ≤ b + 1 := by
    rw [Nat.size_le]; calc q.den ≤ 2 ^ b := hden
      _ < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have s2 : q.num.natAbs.size ≤ 2 * b + 1 := by
    rw [Nat.size_le]; calc q.num.natAbs ≤ 2 ^ b * 2 ^ b := hnum
      _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (2 * b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [encRat_length]; omega
theorem small_of_len (q : ℚ) : small (encRat q).length q := by
  rw [encRat_length]
  have hn := Nat.lt_size_self q.num.natAbs
  have hd := Nat.lt_size_self q.den
  refine ⟨?_, ?_⟩
  · have e : |q| ≤ (q.num.natAbs : ℚ) := by
      have hd1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
      have e2 : (q.num.natAbs : ℚ) = |q| * q.den := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
        simp
      rw [e2]; nlinarith [abs_nonneg q]
    refine e.trans ?_
    have : (q.num.natAbs : ℚ) < 2 ^ q.num.natAbs.size := by exact_mod_cast hn
    refine this.le.trans ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have : (q.den : ℚ) < 2 ^ q.den.size := by exact_mod_cast hd
    refine this.le.trans ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem small_mono {b c : ℕ} {q : ℚ} (h : b ≤ c) (hq : small b q) : small c q :=
  ⟨hq.1.trans (pow_le_pow_right₀ (by norm_num) h), hq.2.trans (pow_le_pow_right₀ (by norm_num) h)⟩
theorem small_zero (b : ℕ) : small b 0 := by
  refine ⟨by simp, ?_⟩
  simp; exact one_le_pow₀ (by norm_num)
theorem small_add {b c : ℕ} {x y : ℚ} (hx : small b x) (hy : small c y) :
    small (b + c + 1) (x + y) := by
  have h1 : (2 : ℚ) ^ b ≤ 2 ^ (b + c) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℚ) ^ c ≤ 2 ^ (b + c) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · calc |x + y| ≤ |x| + |y| := abs_add_le _ _
      _ ≤ 2 ^ b + 2 ^ c := add_le_add hx.1 hy.1
      _ ≤ 2 ^ (b + c + 1) := by rw [pow_succ]; linarith
  · have hd : (x + y).den ≤ x.den * y.den :=
      Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.add_den_dvd x y)
    have : ((x + y).den : ℚ) ≤ (x.den : ℚ) * y.den := by exact_mod_cast hd
    calc ((x + y).den : ℚ) ≤ (x.den : ℚ) * y.den := this
      _ ≤ 2 ^ b * 2 ^ c := mul_le_mul hx.2 hy.2 (by positivity) (by positivity)
      _ = 2 ^ (b + c) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (b + c + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
theorem small_min {b : ℕ} {x y : ℚ} (hx : small b x) (hy : small b y) : small b (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption
abbrev encL3 : (List ℚ × List ℚ × List ℚ) ↪ List Bool :=
  encPair (encList encRat) (encPair (encList encRat) (encList encRat))
theorem ecostG_pt : ComputableInPolyTime
    (fun p : (List ℚ × List ℚ × List ℚ) × ℚ => ecostG p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair encL3 encRat) encRat := by
  unfold ecostG pieceIdx
  fun_prop
@[local fun_prop] theorem ecostG_pt' {α : Type} {input : α ↪ List Bool} {f g h : α → List ℚ} {z : α → ℚ}
    (hf : ComputableInPolyTime f input (encList encRat))
    (hg : ComputableInPolyTime g input (encList encRat))
    (hh : ComputableInPolyTime h input (encList encRat)) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => ecostG (f a) (g a) (h a) (z a)) input encRat :=
  ecostG_pt.comp (g := fun a => ((f a, g a, h a), z a)) ((hf.prod (hg.prod hh)).prod hz)
theorem einvG_pt : ComputableInPolyTime
    (fun p : (List ℚ × List ℚ × List ℚ) × ℚ => einvG p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair encL3 encRat) encRat := by
  unfold einvG
  fun_prop
@[local fun_prop] theorem einvG_pt' {α : Type} {input : α ↪ List Bool} {f g h : α → List ℚ} {z : α → ℚ}
    (hf : ComputableInPolyTime f input (encList encRat))
    (hg : ComputableInPolyTime g input (encList encRat))
    (hh : ComputableInPolyTime h input (encList encRat)) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => einvG (f a) (g a) (h a) (z a)) input encRat :=
  einvG_pt.comp (g := fun a => ((f a, g a, h a), z a)) ((hf.prod (hg.prod hh)).prod hz)
theorem pieceIntG_pt : ComputableInPolyTime
    (fun p : ((List ℚ × List ℚ × List ℚ) × ℚ) × ℕ => pieceIntG p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
    (encPair (encPair encL3 encRat) encUnary) encRat := by
  unfold pieceIntG
  fun_prop
@[local fun_prop] theorem pieceIntG_pt' {α : Type} {input : α ↪ List Bool} {f g h : α → List ℚ}
    {z : α → ℚ} {k : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encRat))
    (hg : ComputableInPolyTime g input (encList encRat))
    (hh : ComputableInPolyTime h input (encList encRat)) (hz : ComputableInPolyTime z input encRat)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => pieceIntG (f a) (g a) (h a) (z a) (k a)) input encRat :=
  pieceIntG_pt.comp (g := fun a => (((f a, g a, h a), z a), k a))
    (((hf.prod (hg.prod hh)).prod hz).prod hk)
theorem epotG_pt : ComputableInPolyTime
    (fun p : (List ℚ × List ℚ × List ℚ) × ℚ => epotG p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair encL3 encRat) encRat := by
  unfold epotG
  fun_prop
@[local fun_prop] theorem epotG_pt' {α : Type} {input : α ↪ List Bool} {f g h : α → List ℚ} {z : α → ℚ}
    (hf : ComputableInPolyTime f input (encList encRat))
    (hg : ComputableInPolyTime g input (encList encRat))
    (hh : ComputableInPolyTime h input (encList encRat)) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => epotG (f a) (g a) (h a) (z a)) input encRat :=
  epotG_pt.comp (g := fun a => ((f a, g a, h a), z a)) ((hf.prod (hg.prod hh)).prod hz)
theorem econjG_pt : ComputableInPolyTime
    (fun p : (List ℚ × List ℚ × List ℚ) × ℚ => econjG p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair encL3 encRat) encRat := by
  unfold econjG
  fun_prop
@[local fun_prop] theorem econjG_pt' {α : Type} {input : α ↪ List Bool} {f g h : α → List ℚ} {z : α → ℚ}
    (hf : ComputableInPolyTime f input (encList encRat))
    (hg : ComputableInPolyTime g input (encList encRat))
    (hh : ComputableInPolyTime h input (encList encRat)) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => econjG (f a) (g a) (h a) (z a)) input encRat :=
  econjG_pt.comp (g := fun a => ((f a, g a, h a), z a)) ((hf.prod (hg.prod hh)).prod hz)
theorem ecost_pt : ComputableInPolyTime (fun p : Edge × ℚ => ecost p.1 p.2)
    (encPair encEdge Encoding.encRat) Encoding.encRat := by
  unfold ecost Edge.bp Edge.sl Edge.of
  fun_prop
theorem einv_pt : ComputableInPolyTime (fun p : Edge × ℚ => einv p.1 p.2)
    (encPair encEdge Encoding.encRat) Encoding.encRat := by
  unfold einv Edge.bp Edge.sl Edge.of
  fun_prop
theorem econj_pt : ComputableInPolyTime (fun p : Edge × ℚ => econj p.1 p.2)
    (encPair encEdge Encoding.encRat) Encoding.encRat := by
  unfold econj Edge.bp Edge.sl Edge.of
  fun_prop
@[local fun_prop] theorem ecost_pt' {α : Type} {input : α ↪ List Bool} {e : α → Edge} {z : α → ℚ}
    (he : ComputableInPolyTime e input encEdge) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => ecost (e a) (z a)) input encRat :=
  ecost_pt.comp (g := fun a => (e a, z a)) (he.prod hz)
@[local fun_prop] theorem einv_pt' {α : Type} {input : α ↪ List Bool} {e : α → Edge} {z : α → ℚ}
    (he : ComputableInPolyTime e input encEdge) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => einv (e a) (z a)) input encRat :=
  einv_pt.comp (g := fun a => (e a, z a)) (he.prod hz)
@[local fun_prop] theorem econj_pt' {α : Type} {input : α ↪ List Bool} {e : α → Edge} {z : α → ℚ}
    (he : ComputableInPolyTime e input encEdge) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun a => econj (e a) (z a)) input encRat :=
  econj_pt.comp (g := fun a => (e a, z a)) (he.prod hz)
def optMinP (a b : Option ℚ) : Option ℚ :=
  if a.isSome then (if b.isSome then some (min (a.getD 0) (b.getD 0)) else a) else b
def optAddP (o : Option ℚ) (b : ℚ) : Option ℚ := if o.isSome then some (o.getD 0 + b) else none
theorem optMin_eq (a b : Option ℚ) : optMin a b = optMinP a b := by
  cases a <;> cases b <;> rfl
theorem optAdd_eq (o : Option ℚ) (b : ℚ) : o.map (fun a => a + b) = optAddP o b := by
  cases o <;> rfl
theorem optMinP_pt : ComputableInPolyTime (fun p : Option ℚ × Option ℚ => optMinP p.1 p.2)
    (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
  unfold optMinP
  fun_prop
@[local fun_prop] theorem optMinP_pt' {α : Type} {input : α ↪ List Bool} {f g : α → Option ℚ}
    (hf : ComputableInPolyTime f input (encOption encRat))
    (hg : ComputableInPolyTime g input (encOption encRat)) :
    ComputableInPolyTime (fun a => optMinP (f a) (g a)) input (encOption encRat) :=
  optMinP_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem optAddP_pt : ComputableInPolyTime (fun p : Option ℚ × ℚ => optAddP p.1 p.2)
    (encPair (encOption encRat) encRat) (encOption encRat) := by
  unfold optAddP
  fun_prop
@[local fun_prop] theorem optAddP_pt' {α : Type} {input : α ↪ List Bool} {f : α → Option ℚ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input (encOption encRat))
    (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => optAddP (f a) (g a)) input (encOption encRat) :=
  optAddP_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem getDB_pt : ComputableInPolyTime (fun p : List (Option ℚ) × ℕ => p.1.getD p.2 none)
    (encPair (encList (encOption encRat)) encNat) (encOption encRat) :=
  .of_tidy (ComputableTidilyInPolyTime.listGetD_binary none (ComputableTidilyInPolyTime.fst _ _)
    (ComputableTidilyInPolyTime.snd _ _))
@[local fun_prop] theorem getDB_pt' {α : Type} {input : α ↪ List Bool} {f : α → List (Option ℚ)}
    {g : α → ℕ} (hf : ComputableInPolyTime f input (encList (encOption encRat)))
    (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a => (f a).getD (g a) none) input (encOption encRat) :=
  getDB_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
def relaxStep (E : List Edge) (w : List ℚ) (dist : List (Option ℚ)) (v : ℕ) (best : Option ℚ)
    (k : ℕ) : Option ℚ :=
  if (E.getD k default).hd = v then
    optMinP best (optAddP (dist.getD (E.getD k default).tl none) (w.getD k 0))
  else best
theorem relax_eq (E : List Edge) (w : List ℚ) (dist : List (Option ℚ)) (v : ℕ) :
    relax E w dist v = (List.range E.length).foldl (relaxStep E w dist v) (dist.getD v none) := by
  unfold relax
  congr 1
  funext best k
  simp only [relaxStep, optMin_eq, optAdd_eq]
theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) (b : β) (hb : P b)
    (hf : ∀ b a, P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih => exact ih _ (hf _ _ hb)
def osmall (b : ℕ) (o : Option ℚ) : Prop := ∀ a, o = some a → small b a
theorem osmall_mono {b c : ℕ} {o : Option ℚ} (h : b ≤ c) (ho : osmall b o) : osmall c o :=
  fun a ha => small_mono h (ho a ha)
theorem osmall_optMinP {b : ℕ} {x y : Option ℚ} (hx : osmall b x) (hy : osmall b y) :
    osmall b (optMinP x y) := by
  intro a ha
  cases x <;> cases y <;> simp [optMinP] at ha
  · subst ha; exact hy _ rfl
  · subst ha; exact hx _ rfl
  · subst ha; exact small_min (hx _ rfl) (hy _ rfl)
theorem osmall_optAddP {b c : ℕ} {x : Option ℚ} {y : ℚ} (hx : osmall b x) (hy : small c y) :
    osmall (b + c + 1) (optAddP x y) := by
  intro a ha
  cases x <;> simp [optAddP] at ha
  subst ha; exact small_add (hx _ rfl) hy
theorem osmall_getD {b : ℕ} {l : List (Option ℚ)} (h : ∀ o ∈ l, osmall b o) (i : ℕ) :
    osmall b (l.getD i none) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => intro a ha; simp at ha
  | some o => exact h o (List.mem_of_getElem? hi)
theorem small_getD {b : ℕ} {l : List ℚ} (h : ∀ q ∈ l, small b q) (i : ℕ) :
    small b (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact small_zero b
  | some o => exact h o (List.mem_of_getElem? hi)
theorem small_elem (l : List ℚ) : ∀ q ∈ l, small (encList encRat l).length q := fun q hq =>
  small_mono (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) l q hq)
    (small_of_len q)
theorem osmall_elem (l : List (Option ℚ)) :
    ∀ o ∈ l, osmall (encList (encOption encRat) l).length o := by
  intro o ho a ha
  subst ha
  have := SizedListEncoding.length_elem_le (encA := encOption encRat)
    (encL := encList (encOption encRat)) l _ ho
  simp only [encOption_some, List.length_cons] at this
  exact small_mono (by omega) (small_of_len a)
theorem len_osmall {b : ℕ} {o : Option ℚ} (h : osmall b o) :
    (encOption encRat o).length ≤ 5 * b + 7 := by
  cases o with
  | none => simp
  | some a => simp only [encOption_some, List.length_cons]; have := small_len (h a rfl); omega
theorem relaxStep_osmall {b : ℕ} (E : List Edge) (w : List ℚ) (dist : List (Option ℚ)) (v : ℕ)
    (Lw : ℕ) (hw : ∀ q ∈ w, small Lw q) (hd : ∀ o ∈ dist, osmall b o) (best : Option ℚ)
    (k : ℕ) (hb : osmall (b + Lw + 1) best) : osmall (b + Lw + 1) (relaxStep E w dist v best k) := by
  unfold relaxStep
  split_ifs
  · exact osmall_optMinP hb (osmall_optAddP (osmall_getD hd _) (small_getD hw _))
  · exact hb
theorem relax_osmall {b : ℕ} (E : List Edge) (w : List ℚ) (dist : List (Option ℚ)) (v : ℕ)
    (Lw : ℕ) (hw : ∀ q ∈ w, small Lw q) (hd : ∀ o ∈ dist, osmall b o) :
    osmall (b + Lw + 1) (relax E w dist v) := by
  rw [relax_eq]
  exact foldl_inv _ _ _ _ (osmall_mono (by omega) (osmall_getD hd _))
    (fun best k hb => relaxStep_osmall E w dist v Lw hw hd best k hb)
theorem len_pt {α β : Type} {input : α ↪ List Bool} {enc : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f input enc) :
    ComputableInPolyTime (fun a => (enc (f a)).length) input encUnary :=
  (encoding_length enc).comp hf
theorem arith1_pt {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (h1 : ComputableInPolyTime f input encUnary) (h2 : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => 5 * (f x + g x + 1) + 7) input encUnary := by
  fun_prop
abbrev encRX : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ ↪ List Bool :=
  encPair (encPair (encPair (encList encEdge) (encList encRat)) (encList (encOption encRat))) encUnary
theorem relaxStep_pt : ComputableInPolyTime
      (fun p : ((((List Edge × List ℚ) × List (Option ℚ)) × ℕ) × Option ℚ) × ℕ =>
        relaxStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encRX (encOption encRat)) encUnary) (encOption encRat) := by
  unfold relaxStep Edge.hd Edge.tl
  fun_prop
theorem relax_growth_pb : PolyBounded (fun x => (encRX x).length)
    (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ => 5 * ((encList (encOption encRat) x.1.2).length +
      (encList encRat x.1.1.2).length + 1) + 7) := by
  have h1 : ComputableInPolyTime (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ =>
    (encList (encOption encRat) x.1.2).length) encRX encUnary := len_pt (by fun_prop)
  have h2 : ComputableInPolyTime (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ =>
    (encList encRat x.1.1.2).length) encRX encUnary := len_pt (by fun_prop)
  exact (arith1_pt h1 h2).polyBounded
theorem relax_pt : ComputableInPolyTime
    (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ => relax x.1.1.1 x.1.1.2 x.1.2 x.2)
    encRX (encOption encRat) := by
  have e : (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ => relax x.1.1.1 x.1.1.2 x.1.2 x.2)
      = fun x => (List.range x.1.1.1.length).foldl
          (relaxStep x.1.1.1 x.1.1.2 x.1.2 x.2) (x.1.2.getD x.2 none) := funext fun x => relax_eq _ _ _ _
  rw [e]
  have hl : ComputableInPolyTime (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ =>
    List.range x.1.1.1.length) encRX (encList encUnary) := by fun_prop
  have hi : ComputableInPolyTime (fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ =>
    x.1.2.getD x.2 none) encRX (encOption encRat) := by fun_prop
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (par := fun x : ((List Edge × List ℚ) × List (Option ℚ)) × ℕ => x)
    (list := fun x => List.range x.1.1.1.length)
    (init := fun x => x.1.2.getD x.2 none)
    (step := fun x best k => relaxStep x.1.1.1 x.1.1.2 x.1.2 x.2 best k)
    (growth := fun x => 5 * ((encList (encOption encRat) x.1.2).length +
      (encList encRat x.1.1.2).length + 1) + 7)
    id' hl hi relaxStep_pt relax_growth_pb
    (by
      intro x best k _
      unfold relaxStep
      split_ifs
      · set Ld := (encList (encOption encRat) x.1.2).length
        set Lw := (encList encRat x.1.1.2).length
        have hc : osmall (Ld + Lw + 1)
            (optAddP (x.1.2.getD (x.1.1.1.getD k default).tl none) (x.1.1.2.getD k 0)) :=
          osmall_optAddP (osmall_getD (osmall_elem _) _) (small_getD (small_elem _) _)
        have hcl := len_osmall hc
        cases best with
        | none =>
          cases hcc : optAddP (x.1.2.getD (x.1.1.1.getD k default).tl none) (x.1.1.2.getD k 0)
          · simp [optMinP]
          · rw [hcc] at hcl; simp [optMinP]; simp at hcl; omega
        | some a =>
          cases hcc : optAddP (x.1.2.getD (x.1.1.1.getD k default).tl none) (x.1.1.2.getD k 0)
          · simp [optMinP]
          · rw [hcc] at hcl
            simp only [optMinP, Option.isSome_some, Option.getD_some, ite_true, encOption_some,
              List.length_cons] at hcl ⊢
            rcases min_choice a ‹ℚ› with h | h <;> rw [h] <;> omega
      · omega)
@[local fun_prop] theorem relax_pt' {α : Type} {input : α ↪ List Bool} {E : α → List Edge} {w : α → List ℚ}
    {d : α → List (Option ℚ)} {v : α → ℕ}
    (hE : ComputableInPolyTime E input (encList encEdge)) (hw : ComputableInPolyTime w input (encList encRat))
    (hd : ComputableInPolyTime d input (encList (encOption encRat)))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a => relax (E a) (w a) (d a) (v a)) input (encOption encRat) :=
  relax_pt.comp (g := fun a => (((E a, w a), d a), v a)) (((hE.prod hw).prod hd).prod hv)
theorem bfStep_pt : ComputableInPolyTime
    (fun p : (List Edge × List ℚ) × List (Option ℚ) => bfStep p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encEdge) (encList encRat)) (encList (encOption encRat)))
    (encList (encOption encRat)) := by
  unfold bfStep
  fun_prop
theorem bfStep_length (E : List Edge) (w : List ℚ) (d : List (Option ℚ)) :
    (bfStep E w d).length = d.length := by simp [bfStep]
theorem arith2_pt {α : Type} {input : α ↪ List Bool} {n k L : α → ℕ}
    (h1 : ComputableInPolyTime n input encUnary) (h2 : ComputableInPolyTime k input encUnary)
    (h3 : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun x => n x * (2 * (5 * (k x * (L x + 1)) + 7) + 1)) input encUnary := by
  fun_prop
abbrev encBF : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encPair (encList encEdge) (encList encRat)) (encPair encUnary (encPair encNat encUnary))
def toB (n : ℕ) : ℕ := n
@[local fun_prop] theorem toB_pt {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (h : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => toB (f a)) input encNat := unary_to_binary.comp h
theorem bfInit_pt0 : ComputableInPolyTime (fun x : ℕ × ℕ => bfInit x.1 x.2)
    (encPair encUnary encNat) (encList (encOption encRat)) := by
  have : (fun x : ℕ × ℕ => bfInit x.1 x.2) = fun x => (List.range x.1).map
      (fun v => if toB v = x.2 then some 0 else none) := by
    funext x; rfl
  rw [this]
  fun_prop
theorem bfInit_pt : ComputableInPolyTime (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) =>
    bfInit x.2.1 x.2.2.1) encBF (encList (encOption encRat)) :=
  bfInit_pt0.comp (g := fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => (x.2.1, x.2.2.1)) (by fun_prop)
theorem bfRound_size_pb : PolyBounded (fun x => (encBF x).length)
    (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) =>
      x.2.1 * (2 * (5 * (x.2.2.2 * ((encList encRat x.1.2).length + 1)) + 7) + 1)) := by
  have h3 : ComputableInPolyTime (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) =>
    (encList encRat x.1.2).length) encBF encUnary := len_pt (by fun_prop)
  have h1 : ComputableInPolyTime (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => x.2.1)
    encBF encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => x.2.2.2)
    encBF encUnary := by fun_prop
  exact (arith2_pt h1 h2 h3).polyBounded
theorem bfRound_pt : ComputableInPolyTime
    (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => bfRound x.2.1 x.1.1 x.1.2 x.2.2.1 x.2.2.2)
    encBF (encList (encOption encRat)) := by
  have hpar : ComputableInPolyTime (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => x.1)
    encBF (encPair (encList encEdge) (encList encRat)) := by fun_prop
  have hcount : ComputableInPolyTime (fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => x.2.2.2)
    encBF encUnary := by fun_prop
  exact (iterateWith_spec (par := fun x : (List Edge × List ℚ) × (ℕ × ℕ × ℕ) => x.1)
    (count := fun x => x.2.2.2) (init := fun x => bfInit x.2.1 x.2.2.1)
    (step := fun p st => bfStep p.1 p.2 st) hpar hcount bfInit_pt bfStep_pt
    (fun x i st => st.length = x.2.1 ∧
      ∀ o ∈ st, osmall (i * ((encList encRat x.1.2).length + 1)) o)
    (by
      intro x
      refine ⟨by simp [bfInit], fun o ho a ha => ?_⟩
      simp only [bfInit, List.mem_map] at ho
      obtain ⟨v, -, rfl⟩ := ho
      by_cases h0 : v = x.2.2.1
      · rw [if_pos h0] at ha; cases ha; exact small_zero _
      · rw [if_neg h0] at ha; cases ha)
    (by
      intro x i st _ h
      refine ⟨by rw [bfStep_length]; exact h.1, fun o ho => ?_⟩
      simp only [bfStep, List.mem_map] at ho
      obtain ⟨v, -, rfl⟩ := ho
      have := relax_osmall x.1.1 x.1.2 st v _ (small_elem _) h.2
      refine osmall_mono ?_ this
      rw [Nat.add_one_mul]; omega)
    bfRound_size_pb
    (by
      intro x i st hi h
      refine (length_encList_le _ _ (b := 5 * (x.2.2.2 * ((encList encRat x.1.2).length + 1)) + 7)
        (fun o ho => ?_)).trans ?_
      · refine (len_osmall (osmall_mono ?_ (h.2 o ho)))
        exact Nat.mul_le_mul_right _ hi
      · rw [h.1])).1
@[local fun_prop] theorem bfRound_pt' {α : Type} {input : α ↪ List Bool} {n s k : α → ℕ}
    {E : α → List Edge} {w : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hE : ComputableInPolyTime E input (encList encEdge))
    (hw : ComputableInPolyTime w input (encList encRat)) (hs : ComputableInPolyTime s input encNat)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => bfRound (n a) (E a) (w a) (s a) (k a)) input
      (encList (encOption encRat)) :=
  bfRound_pt.comp (g := fun a => ((E a, w a), (n a, s a, k a))) ((hE.prod hw).prod (hn.prod (hs.prod hk)))
def bsFind (nV : ℕ) (E : List Edge) (w : List ℚ) (s : ℕ) (st : ℕ × ℕ × List ℕ) : Option ℕ :=
  (List.range E.length).find? (fun k =>
    decide ((E.getD k default).hd = st.2.1) &&
    decide (optAddP ((bfRound nV E w s (st.1 - 1)).getD (E.getD k default).tl none) (w.getD k 0) =
      (bfRound nV E w s st.1).getD st.2.1 none))
def backStepP (nV : ℕ) (E : List Edge) (w : List ℚ) (s : ℕ) (st : ℕ × ℕ × List ℕ) :
    ℕ × ℕ × List ℕ :=
  if st.1 = 0 then st else
  if (bfRound nV E w s (st.1 - 1)).getD st.2.1 none = (bfRound nV E w s st.1).getD st.2.1 none then
    (st.1 - 1, st.2.1, st.2.2)
  else if (bsFind nV E w s st).isSome then
    (st.1 - 1, (E.getD ((bsFind nV E w s st).getD 0) default).tl,
      (bsFind nV E w s st).getD 0 :: st.2.2)
  else (st.1 - 1, st.2.1, st.2.2)
theorem backStep_eq (nV : ℕ) (E : List Edge) (w : List ℚ) (s : ℕ) (st : ℕ × ℕ × List ℕ) :
    backStep nV E w s st = backStepP nV E w s st := by
  have hf : (List.range E.length).find? (fun k =>
        decide ((E.getD k default).hd = st.2.1) &&
        decide (((bfRound nV E w s (st.1 - 1)).getD (E.getD k default).tl none).map
          (fun a => a + w.getD k 0) = (bfRound nV E w s st.1).getD st.2.1 none)) =
      bsFind nV E w s st := by
    unfold bsFind
    congr 1
    funext k
    rw [optAdd_eq]
  unfold backStep backStepP
  rw [hf]
  split_ifs <;> try rfl
  · rename_i h1 h2 h3
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h3
    rw [hk]; rfl
  · rename_i h1 h2 h3
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h3
    rw [h3]
abbrev encBP : (ℕ × List Edge × List ℚ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair (encList encEdge) (encPair (encList encRat) encNat))
abbrev encBS : (ℕ × ℕ × List ℕ) ↪ List Bool := encPair encUnary (encPair encNat (encList encUnary))
theorem bsFind_pt : ComputableInPolyTime
    (fun p : (ℕ × List Edge × List ℚ × ℕ) × (ℕ × ℕ × List ℕ) => bsFind p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (encPair encBP encBS) (encOption encUnary) := by
  unfold bsFind Edge.hd Edge.tl
  fun_prop
@[local fun_prop] theorem bsFind_pt' {α : Type} {input : α ↪ List Bool} {p : α → ℕ × List Edge × List ℚ × ℕ}
    {st : α → ℕ × ℕ × List ℕ} (hp : ComputableInPolyTime p input encBP)
    (hs : ComputableInPolyTime st input encBS) :
    ComputableInPolyTime (fun a => bsFind (p a).1 (p a).2.1 (p a).2.2.1 (p a).2.2.2 (st a)) input
      (encOption encUnary) :=
  bsFind_pt.comp (g := fun a => (p a, st a)) (hp.prod hs)
theorem backStepP_pt : ComputableInPolyTime
    (fun p : (ℕ × List Edge × List ℚ × ℕ) × (ℕ × ℕ × List ℕ) =>
      backStepP p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (encPair encBP encBS) encBS := by
  unfold backStepP Edge.tl
  fun_prop
theorem lenPair {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (a : α) (b : β) :
    (encPair e1 e2 (a, b)).length = 2 * (e1 a).length + 1 + (e2 b).length := by
  show (Turing.MultiTapeTM.frame (e1 a) ++ e2 b).length = _
  simp [Turing.MultiTapeTM.frame]
  ring
theorem lenUnary (n : ℕ) : (encUnary n).length = n := by simp [encUnary_apply]
theorem len_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
theorem bsFind_lt {nV : ℕ} {E : List Edge} {w : List ℚ} {s : ℕ} {st : ℕ × ℕ × List ℕ} {k : ℕ}
    (h : bsFind nV E w s st = some k) : k < E.length := by
  unfold bsFind at h
  have := List.mem_of_find?_eq_some h
  simpa using this
theorem backStepP_growth (nV : ℕ) (E : List Edge) (w : List ℚ) (s : ℕ) (st : ℕ × ℕ × List ℕ) :
    (encBS (backStepP nV E w s st)).length ≤
      (encBS st).length + (5 * (encList encEdge E).length + 5) := by
  obtain ⟨c, t, L⟩ := st
  have G1 := len_le_encList encEdge E
  unfold backStepP
  split_ifs with h1 h2 h3
  · omega
  · simp only [encBS, lenPair, lenUnary]; omega
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h3
    have hlt := bsFind_lt hk
    rw [hk]
    have hmem : E.getD k default ∈ E := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have h4 := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encList encEdge) E _ hmem
    have h5 : (encNat (E.getD k default).tl).length ≤ (encEdge (E.getD k default)).length := by
      obtain ⟨a, r⟩ := E.getD k default
      show (encNat a).length ≤ (encPair encNat _ (a, r)).length
      rw [lenPair]; omega
    simp only [encBS, lenPair, lenUnary, Option.getD_some, length_encList, List.map_cons,
      List.sum_cons] at h4 h5 ⊢
    simp only [length_encList] at G1 h4
    omega
  · simp only [encBS, lenPair, lenUnary]; omega
theorem arith3_pt {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (h1 : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun x => 5 * f x + 5) input encUnary := by
  fun_prop
theorem walk_growth_pb : PolyBounded (fun x => (encPair encBP encNat x).length)
    (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ => 5 * (encList encEdge x.1.2.1).length + 5) := by
  have h1 : ComputableInPolyTime (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ =>
    (encList encEdge x.1.2.1).length) (encPair encBP encNat) encUnary := len_pt (by fun_prop)
  exact (arith3_pt h1).polyBounded
theorem walkState_pt : ComputableInPolyTime
    (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ =>
      (backStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)^[x.1.1] (x.1.1, x.2, []))
    (encPair encBP encNat) encBS := by
  have e : (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ =>
      (backStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)^[x.1.1] (x.1.1, x.2, [])) =
      fun x => (fun st => backStepP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 st)^[x.1.1] (x.1.1, x.2, []) := by
    funext x
    have : backStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 =
        fun st => backStepP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 st := funext (backStep_eq _ _ _ _)
    rw [this]
  rw [e]
  have hpar : ComputableInPolyTime (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ => x.1)
    (encPair encBP encNat) encBP := by fun_prop
  have hcount : ComputableInPolyTime (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ => x.1.1)
    (encPair encBP encNat) encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ =>
    ((x.1.1, x.2, []) : ℕ × ℕ × List ℕ)) (encPair encBP encNat) encBS := by fun_prop
  exact iterateWith_of_bounded_growth (par := fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ => x.1)
    (count := fun x => x.1.1) (init := fun x => ((x.1.1, x.2, []) : ℕ × ℕ × List ℕ))
    (step := fun p st => backStepP p.1 p.2.1 p.2.2.1 p.2.2.2 st)
    hpar hcount hinit backStepP_pt walk_growth_pb
    (fun x st => backStepP_growth _ _ _ _ st)
theorem walkTo_pt : ComputableInPolyTime
    (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ => walkTo x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encBP encNat) (encList encUnary) := by
  unfold walkTo
  have h := walkState_pt
  fun_prop
@[local fun_prop] theorem walkTo_pt' {α : Type} {input : α ↪ List Bool} {n s t : α → ℕ}
    {E : α → List Edge} {w : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hE : ComputableInPolyTime E input (encList encEdge))
    (hw : ComputableInPolyTime w input (encList encRat)) (hs : ComputableInPolyTime s input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun a => walkTo (n a) (E a) (w a) (s a) (t a)) input (encList encUnary) :=
  walkTo_pt.comp (g := fun a => ((n a, E a, w a, s a), t a)) ((hn.prod (hE.prod (hw.prod hs))).prod ht)
theorem lmax_pt : ComputableInPolyTime (fun l : List ℚ => l.foldl max 0) (encList encRat) encRat := by
  have hs : ComputableInPolyTime (fun p : (List ℚ × ℚ) × ℚ => max p.1.2 p.2)
      (encPair (encPair (encList encRat) encRat) encRat) encRat := by fun_prop
  exact foldlWith_of_bounded_growth (encA := encRat) (encL := encList encRat)
    (par := fun l : List ℚ => l) (list := fun l => l) (init := fun _ => 0)
    (step := fun _ st v => max st v) (growth := fun l => (encList encRat l).length)
    id' id' (by fun_prop) hs (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
    (by
      intro l st v hv
      have := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) l v hv
      rcases max_choice st v with h | h <;> rw [h] <;> omega)
@[local fun_prop] theorem lmax_pt' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (h : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => (f a).foldl max 0) input encRat := lmax_pt.comp h
theorem encNat_len (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]
theorem lprod_pt : ComputableInPolyTime (fun l : List ℕ => l.prod) (encList encNat) encNat := by
  have hs : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2 * p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat := by fun_prop
  have e : (fun l : List ℕ => l.prod) = fun l => l.foldl (fun st v => st * v) 1 := by
    funext l; rw [List.prod_eq_foldl]
  rw [e]
  exact foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (par := fun l : List ℕ => l) (list := fun l => l) (init := fun _ => 1)
    (step := fun _ st v => st * v) (growth := fun l => (encList encNat l).length)
    id' id' (by fun_prop) hs (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
    (by
      intro l st v hv
      have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l v hv
      rw [encNat_len] at this ⊢
      rw [encNat_len]
      refine le_trans ?_ (Nat.add_le_add_left this _)
      rw [Nat.size_le]
      calc st * v < 2 ^ st.size * 2 ^ v.size := by
            rcases Nat.eq_zero_or_pos v with hv0 | hv0
            · subst hv0; simp
            · exact Nat.mul_lt_mul_of_lt_of_le' (Nat.lt_size_self st) (Nat.lt_size_self v).le hv0
        _ = 2 ^ (st.size + v.size) := by rw [pow_add])
@[local fun_prop] theorem lprod_pt' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (h : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a => (f a).prod) input encNat := lprod_pt.comp h
theorem cY_pt : ComputableInPolyTime cY encInp encRat := by
  unfold cY dsum Inp.C Inp.E Comm.dem; fun_prop
@[local fun_prop] theorem cY_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (h : ComputableInPolyTime f input encInp) : ComputableInPolyTime (fun a => cY (f a)) input encRat :=
  cY_pt.comp h
theorem cM_pt : ComputableInPolyTime cM encInp encRat := by
  unfold cM cQ dsum Inp.C Inp.E Comm.dem Edge.g; fun_prop
@[local fun_prop] theorem cM_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (h : ComputableInPolyTime f input encInp) : ComputableInPolyTime (fun a => cM (f a)) input encRat :=
  cM_pt.comp h
theorem cTlow_pt : ComputableInPolyTime cTlow encInp encRat := by
  unfold cTlow chmin crad Inp.E Inp.B; fun_prop
theorem distTo_pt : ComputableInPolyTime
    (fun x : (ℕ × List Edge × List ℚ × ℕ) × ℕ => distTo x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair (encList encEdge) (encPair (encList encRat) encNat))) encNat)
    encRat := by
  unfold distTo
  fun_prop
@[local fun_prop] theorem distTo_pt' {α : Type} {input : α ↪ List Bool} {n s t : α → ℕ}
    {E : α → List Edge} {w : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hE : ComputableInPolyTime E input (encList encEdge))
    (hw : ComputableInPolyTime w input (encList encRat)) (hs : ComputableInPolyTime s input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun a => distTo (n a) (E a) (w a) (s a) (t a)) input encRat :=
  distTo_pt.comp (g := fun a => ((n a, E a, w a, s a), t a)) ((hn.prod (hE.prod (hw.prod hs))).prod ht)
abbrev encIYM : (Inp × List ℚ) × ℚ ↪ List Bool := encPair (encPair encInp (encList encRat)) encRat
theorem wvec_pt : ComputableInPolyTime (fun x : (Inp × List ℚ) × ℚ => wvec x.1.1 x.1.2 x.2)
    encIYM (encList encRat) := by
  unfold wvec mkV getV Inp.edge Inp.nE Inp.E Edge.g
  fun_prop
@[local fun_prop] theorem wvec_pt' {α : Type} {input : α ↪ List Bool} {I : α → Inp} {y : α → List ℚ}
    {μ : α → ℚ} (hI : ComputableInPolyTime I input encInp)
    (hy : ComputableInPolyTime y input (encList encRat)) (hμ : ComputableInPolyTime μ input encRat) :
    ComputableInPolyTime (fun a => wvec (I a) (y a) (μ a)) input (encList encRat) :=
  wvec_pt.comp (g := fun a => ((I a, y a), μ a)) ((hI.prod hy).prod hμ)
theorem dualVal_pt : ComputableInPolyTime (fun x : (Inp × List ℚ) × ℚ => dualVal x.1.1 x.1.2 x.2)
    encIYM encRat := by
  unfold dualVal getV Inp.edge Inp.nE Inp.E Inp.C Inp.nV Inp.B Comm.dem Comm.src Comm.snk
  fun_prop
theorem supgrad_pt : ComputableInPolyTime (fun x : (Inp × List ℚ) × ℚ => supgrad x.1.1 x.1.2 x.2)
    encIYM (encList encRat) := by
  unfold supgrad mkV getV Inp.edge Inp.nE Inp.E Inp.C Inp.nV Inp.B Comm.dem Comm.src Comm.snk Edge.g
  fun_prop
@[local fun_prop] theorem dualVal_pt' {α : Type} {input : α ↪ List Bool} {I : α → Inp} {y : α → List ℚ}
    {μ : α → ℚ} (hI : ComputableInPolyTime I input encInp)
    (hy : ComputableInPolyTime y input (encList encRat)) (hμ : ComputableInPolyTime μ input encRat) :
    ComputableInPolyTime (fun a => dualVal (I a) (y a) (μ a)) input encRat :=
  dualVal_pt.comp (g := fun a => ((I a, y a), μ a)) ((hI.prod hy).prod hμ)
@[local fun_prop] theorem supgrad_pt' {α : Type} {input : α ↪ List Bool} {I : α → Inp} {y : α → List ℚ}
    {μ : α → ℚ} (hI : ComputableInPolyTime I input encInp)
    (hy : ComputableInPolyTime y input (encList encRat)) (hμ : ComputableInPolyTime μ input encRat) :
    ComputableInPolyTime (fun a => supgrad (I a) (y a) (μ a)) input (encList encRat) :=
  supgrad_pt.comp (g := fun a => ((I a, y a), μ a)) ((hI.prod hy).prod hμ)
@[local fun_prop] theorem cTlow_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (h : ComputableInPolyTime f input encInp) :
    ComputableInPolyTime (fun a => cTlow (f a)) input encRat := cTlow_pt.comp h
def oracleP (I : Inp) (z : List ℚ) : Option (List ℚ) :=
  if ((List.range I.nE).find? (fun k => decide (getV z k < 0))).isSome then
    some (unitVec I.dim (((List.range I.nE).find? (fun k => decide (getV z k < 0))).getD 0) (-1))
  else if ((List.range I.nE).find? (fun k => decide (cY I < getV z k))).isSome then
    some (unitVec I.dim (((List.range I.nE).find? (fun k => decide (cY I < getV z k))).getD 0) 1)
  else if getV z I.nE < 0 then some (unitVec I.dim I.nE (-1))
  else if cM I < getV z I.nE then some (unitVec I.dim I.nE 1)
  else if getV z (I.nE + 1) < cTlow I then some (unitVec I.dim (I.nE + 1) (-1))
  else if dualVal I (z.take I.nE) (getV z I.nE) < getV z (I.nE + 1) then
    some ((supgrad I (z.take I.nE) (getV z I.nE)).map (fun v => -v) ++ [1])
  else none
theorem oracle_eq (I : Inp) (z : List ℚ) : oracle I z = oracleP I z := by
  unfold oracle oracleP
  cases h1 : (List.range I.nE).find? (fun k => decide (getV z k < 0)) with
  | some k => rfl
  | none =>
    cases h2 : (List.range I.nE).find? (fun k => decide (cY I < getV z k)) with
    | some k => rfl
    | none => rfl
theorem nE_pt : ComputableInPolyTime Inp.nE encInp encUnary := by
  unfold Inp.nE Inp.E; fun_prop
@[local fun_prop] theorem nE_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (h : ComputableInPolyTime f input encInp) :
    ComputableInPolyTime (fun a => (f a).nE) input encUnary := nE_pt.comp h
theorem unitVec_pt : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => unitVec p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encRat) (encList encRat) := by
  unfold unitVec mkV; fun_prop
@[local fun_prop] theorem unitVec_pt' {α : Type} {input : α ↪ List Bool} {n i : α → ℕ} {q : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hq : ComputableInPolyTime q input encRat) :
    ComputableInPolyTime (fun a => unitVec (n a) (i a) (q a)) input (encList encRat) :=
  unitVec_pt.comp (g := fun a => ((n a, i a), q a)) ((hn.prod hi).prod hq)
theorem getV_pt : ComputableInPolyTime (fun p : List ℚ × ℕ => getV p.1 p.2)
    (encPair (encList encRat) encUnary) encRat := by
  unfold getV; fun_prop
@[local fun_prop] theorem getV_pt' {α : Type} {input : α ↪ List Bool} {l : α → List ℚ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encRat)) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => getV (l a) (i a)) input encRat :=
  getV_pt.comp (g := fun a => (l a, i a)) (hl.prod hi)
def fNeg (I : Inp) (z : List ℚ) : Option ℕ := (List.range I.nE).find? (fun k => decide (getV z k < 0))
def fBig (I : Inp) (z : List ℚ) : Option ℕ := (List.range I.nE).find? (fun k => decide (cY I < getV z k))
theorem fNeg_pt : ComputableInPolyTime (fun p : Inp × List ℚ => fNeg p.1 p.2)
    (encPair encInp (encList encRat)) (encOption encUnary) := by unfold fNeg; fun_prop
theorem fBig_pt : ComputableInPolyTime (fun p : Inp × List ℚ => fBig p.1 p.2)
    (encPair encInp (encList encRat)) (encOption encUnary) := by unfold fBig; fun_prop
def oracleTail (I : Inp) (z : List ℚ) : Option (List ℚ) :=
  if getV z I.nE < 0 then some (unitVec I.dim I.nE (-1))
  else if cM I < getV z I.nE then some (unitVec I.dim I.nE 1)
  else if getV z (I.nE + 1) < cTlow I then some (unitVec I.dim (I.nE + 1) (-1))
  else if dualVal I (z.take I.nE) (getV z I.nE) < getV z (I.nE + 1) then
    some ((supgrad I (z.take I.nE) (getV z I.nE)).map (fun v => -v) ++ [1])
  else none
theorem oracleTail_pt : ComputableInPolyTime (fun p : Inp × List ℚ => oracleTail p.1 p.2)
    (encPair encInp (encList encRat)) (encOption (encList encRat)) := by
  unfold oracleTail Inp.dim; fun_prop
theorem oracleP_eq (I : Inp) (z : List ℚ) : oracleP I z =
    if (fNeg I z).isSome then some (unitVec I.dim ((fNeg I z).getD 0) (-1))
    else if (fBig I z).isSome then some (unitVec I.dim ((fBig I z).getD 0) 1)
    else oracleTail I z := rfl
theorem oracleP_pt : ComputableInPolyTime (fun p : Inp × List ℚ => oracleP p.1 p.2)
    (encPair encInp (encList encRat)) (encOption (encList encRat)) := by
  have e : (fun p : Inp × List ℚ => oracleP p.1 p.2) = fun p =>
      if (fNeg p.1 p.2).isSome then some (unitVec p.1.dim ((fNeg p.1 p.2).getD 0) (-1))
      else if (fBig p.1 p.2).isSome then some (unitVec p.1.dim ((fBig p.1 p.2).getD 0) 1)
      else oracleTail p.1 p.2 := funext fun p => oracleP_eq p.1 p.2
  rw [e]
  have h1 := fNeg_pt
  have h2 := fBig_pt
  have h3 := oracleTail_pt
  unfold Inp.dim
  fun_prop
end CPT2.PT1
namespace CPT2
open Turing.MultiTapeTM
theorem ecost_pt : ComputableInPolyTime (fun p : Edge × ℚ => ecost p.1 p.2)
    (encPair encEdge Encoding.encRat) Encoding.encRat := PT1.ecost_pt
theorem einv_pt : ComputableInPolyTime (fun p : Edge × ℚ => einv p.1 p.2)
    (encPair encEdge Encoding.encRat) Encoding.encRat := PT1.einv_pt
theorem oracle_pt : ComputableInPolyTime (fun p : Inp × List ℚ => oracle p.1 p.2)
    (encPair encInp (encList Encoding.encRat)) (encOption (encList Encoding.encRat)) := by
  have e : (fun p : Inp × List ℚ => oracle p.1 p.2) = fun p => PT1.oracleP p.1 p.2 :=
    funext fun p => PT1.oracle_eq p.1 p.2
  rw [e]
  exact PT1.oracleP_pt
end CPT2
end

section
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Encoding (encRat)
namespace CPT2.PT2
theorem vertsOf_pt : ComputableInPolyTime vertsOf encInpB (encList encNat) := by
  unfold vertsOf Inp.E Inp.C Edge.tl Edge.hd Comm.src Comm.snk
  fun_prop
@[fun_prop] theorem vertsOf_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (hf : ComputableInPolyTime f input encInpB) :
    ComputableInPolyTime (fun a => vertsOf (f a)) input (encList encNat) := vertsOf_pt.comp hf
theorem cid_pt : ComputableInPolyTime (fun p : Inp × ℕ => cid p.1 p.2) (encPair encInpB encNat) encUnary := by
  unfold cid
  fun_prop
@[fun_prop] theorem cid_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encInpB) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a => cid (f a) (g a)) input encUnary :=
  cid_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem cidB_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encInpB) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a => cid (f a) (g a)) input encNat :=
  unary_to_binary.comp (cid_pt' hf hg)
theorem relE_pt : ComputableInPolyTime (fun p : Inp × Edge => ((cid p.1 p.2.tl, cid p.1 p.2.hd, p.2.2.2) : Edge))
    (encPair encInpB encEdge) encEdge := by
  unfold Edge.tl Edge.hd
  fun_prop
theorem relC_pt : ComputableInPolyTime (fun p : Inp × Comm => ((cid p.1 p.2.src, cid p.1 p.2.snk, p.2.2.2) : Comm))
    (encPair encInpB encComm) encComm := by
  unfold Comm.src Comm.snk
  fun_prop
theorem compress_pt0 : ComputableInPolyTime compress encInpB encInp := by
  have h1 : ComputableInPolyTime (fun I : Inp => I.E.map (fun e => ((cid I e.tl, cid I e.hd, e.2.2) : Edge))) encInpB (encList encEdge) :=
    mapWithInput (by unfold Inp.E; fun_prop) relE_pt
  have h2 : ComputableInPolyTime (fun I : Inp => I.C.map (fun c => ((cid I c.src, cid I c.snk, c.2.2) : Comm))) encInpB (encList encComm) :=
    mapWithInput (by unfold Inp.C; fun_prop) relC_pt
  have h3 : ComputableInPolyTime (fun I : Inp => (vertsOf I).length) encInpB encUnary := by fun_prop
  have h4 : ComputableInPolyTime (fun I : Inp => I.B) encInpB encRat := by unfold Inp.B; fun_prop
  exact (h3.prod (h1.prod (h2.prod h4))).of_enc_eq fun I => rfl
@[fun_prop] theorem natAbs_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => (f a).natAbs) input encNat :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_natAbs).comp hf
theorem unarySum_pt : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have : ComputableInPolyTime (fun l : List ℕ => (l.flatMap (fun n => List.replicate n true)).length)
      (encList encUnary) encUnary := by fun_prop
  convert this using 1
  funext l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.sum_cons, ih]
@[fun_prop] theorem unarySum_pt' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a => (f a).sum) input encUnary := unarySum_pt.comp hf
theorem sIn_pt : ComputableInPolyTime sIn encInp encUnary := by
  unfold sIn Inp.E Inp.C Inp.B Edge.bp Edge.sl Edge.of Edge.g Comm.dem
  fun_prop
theorem vB_pt : ComputableInPolyTime vB encInp encUnary := by
  unfold vB Inp.nE Inp.nV Inp.E Inp.C
  fun_prop
theorem deltaBits_pt : ComputableInPolyTime deltaBits encInp encUnary := by
  have h1 := vB_pt
  have h2 := sIn_pt
  have h3 : ComputableInPolyTime (fun I : Inp => I.C.length) encInp encUnary := by unfold Inp.C; fun_prop
  unfold deltaBits
  fun_prop
theorem cDelta_pt0 : ComputableInPolyTime cDelta encInp encNat := by
  unfold cDelta
  have := deltaBits_pt
  fun_prop
@[fun_prop] theorem ecost_pt' {α : Type} {input : α ↪ List Bool} {f : α → Edge} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encEdge) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => ecost (f a) (g a)) input encRat :=
  ecost_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem einv_pt' {α : Type} {input : α ↪ List Bool} {f : α → Edge} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encEdge) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => einv (f a) (g a)) input encRat :=
  einv_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem pieceInt_pt : ComputableInPolyTime (fun p : (List ℚ × List ℚ × List ℚ × ℚ) × ℕ =>
    pieceIntG p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (encPair (encPair (encList encRat) (encPair (encList encRat) (encPair (encList encRat) encRat))) encUnary)
    encRat := by
  unfold pieceIntG
  fun_prop
@[fun_prop] theorem pieceInt_pt' {α : Type} {input : α ↪ List Bool} {a b c : α → List ℚ} {z : α → ℚ} {k : α → ℕ}
    (ha : ComputableInPolyTime a input (encList encRat)) (hb : ComputableInPolyTime b input (encList encRat))
    (hc : ComputableInPolyTime c input (encList encRat)) (hz : ComputableInPolyTime z input encRat)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => pieceIntG (a x) (b x) (c x) (z x) (k x)) input encRat :=
  pieceInt_pt.comp (g := fun x => ((a x, b x, c x, z x), k x)) ((ha.prod (hb.prod (hc.prod hz))).prod hk)
theorem epot_pt : ComputableInPolyTime (fun p : Edge × ℚ => epot p.1 p.2) (encPair encEdge encRat) encRat := by
  unfold epot epotG Edge.bp Edge.sl Edge.of
  fun_prop
@[fun_prop] theorem epot_pt' {α : Type} {input : α ↪ List Bool} {f : α → Edge} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encEdge) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => epot (f a) (g a)) input encRat :=
  epot_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem econj_pt : ComputableInPolyTime (fun p : Edge × ℚ => econj p.1 p.2) (encPair encEdge encRat) encRat := by
  have h : ComputableInPolyTime (fun p : Edge × ℚ => p.2 * einv p.1 p.2 - epot p.1 (einv p.1 p.2))
      (encPair encEdge encRat) encRat := by fun_prop
  exact h.of_enc_eq fun p => rfl
@[fun_prop] theorem econj_pt' {α : Type} {input : α ↪ List Bool} {f : α → Edge} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encEdge) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => econj (f a) (g a)) input encRat :=
  econj_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem fmax_mem : ∀ (l : List ℚ) (a : ℚ), l.foldl max a ∈ a :: l
  | [], a => by simp
  | b :: l, a => by
    rw [List.foldl_cons]
    have h := fmax_mem l (max a b)
    rcases List.mem_cons.1 h with h | h
    · rw [h]; rcases max_choice a b with h' | h' <;> simp [h']
    · simp [h]
theorem fmax_ge : ∀ (l : List ℚ) (a : ℚ), ∀ y ∈ a :: l, y ≤ l.foldl max a
  | [], a => by simp
  | b :: l, a => by
    intro y hy
    have := fmax_ge l (max a b)
    simp only [List.foldl_cons, List.mem_cons] at hy ⊢
    have h0 : max a b ≤ List.foldl max (max a b) l := this _ (by simp)
    rcases hy with hy | hy | hy
    · subst hy; exact (le_max_left _ _).trans h0
    · subst hy; exact (le_max_right _ _).trans h0
    · exact this _ (by simp [hy])
theorem foldl_max_eq (l : List ℚ) (a : ℚ) : l.foldl max a =
    ((a :: l).filter (fun x => (a :: l).all (fun y => decide (y ≤ x)))).head?.getD a := by
  have hm := fmax_mem l a
  have hg := fmax_ge l a
  have hmf : l.foldl max a ∈ (a :: l).filter (fun x => (a :: l).all (fun y => decide (y ≤ x))) := by
    rw [List.mem_filter]; exact ⟨hm, by simpa using hg⟩
  cases hf : (a :: l).filter (fun x => (a :: l).all (fun y => decide (y ≤ x))) with
  | nil => rw [hf] at hmf; simp at hmf
  | cons x t =>
    have hx : x ∈ (a :: l).filter (fun x => (a :: l).all (fun y => decide (y ≤ x))) := by
      rw [hf]; simp
    rw [List.mem_filter] at hx
    simp only [List.all_eq_true, decide_eq_true_eq] at hx
    simp only [List.head?_cons, Option.getD_some]
    exact le_antisymm (hx.2 _ hm) (hg _ hx.1)
theorem fmin_mem : ∀ (l : List ℚ) (a : ℚ), l.foldl min a ∈ a :: l
  | [], a => by simp
  | b :: l, a => by
    rw [List.foldl_cons]
    have h := fmin_mem l (min a b)
    rcases List.mem_cons.1 h with h | h
    · rw [h]; rcases min_choice a b with h' | h' <;> simp [h']
    · simp [h]
theorem fmin_le : ∀ (l : List ℚ) (a : ℚ), ∀ y ∈ a :: l, l.foldl min a ≤ y
  | [], a => by simp
  | b :: l, a => by
    intro y hy
    have := fmin_le l (min a b)
    simp only [List.foldl_cons, List.mem_cons] at hy ⊢
    have h0 : List.foldl min (min a b) l ≤ min a b := this _ (by simp)
    rcases hy with hy | hy | hy
    · subst hy; exact h0.trans (min_le_left _ _)
    · subst hy; exact h0.trans (min_le_right _ _)
    · exact this _ (by simp [hy])
theorem foldl_min_eq (l : List ℚ) (a : ℚ) : l.foldl min a =
    ((a :: l).filter (fun x => (a :: l).all (fun y => decide (x ≤ y)))).head?.getD a := by
  have hm := fmin_mem l a
  have hg := fmin_le l a
  have hmf : l.foldl min a ∈ (a :: l).filter (fun x => (a :: l).all (fun y => decide (x ≤ y))) := by
    rw [List.mem_filter]; exact ⟨hm, by simpa using hg⟩
  cases hf : (a :: l).filter (fun x => (a :: l).all (fun y => decide (x ≤ y))) with
  | nil => rw [hf] at hmf; simp at hmf
  | cons x t =>
    have hx : x ∈ (a :: l).filter (fun x => (a :: l).all (fun y => decide (x ≤ y))) := by
      rw [hf]; simp
    rw [List.mem_filter] at hx
    simp only [List.all_eq_true, decide_eq_true_eq] at hx
    simp only [List.head?_cons, Option.getD_some]
    exact le_antisymm (hg _ hx.1) (hx.2 _ hm)
theorem fmaxQ_pt : ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.foldl max p.2)
    (encPair (encList encRat) encRat) encRat := by
  have h : ComputableInPolyTime (fun p : List ℚ × ℚ =>
      ((p.2 :: p.1).filter (fun x => (p.2 :: p.1).all (fun y => decide (y ≤ x)))).head?.getD p.2)
      (encPair (encList encRat) encRat) encRat := by fun_prop
  convert h using 1; funext p; exact foldl_max_eq _ _
theorem fminQ_pt : ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.foldl min p.2)
    (encPair (encList encRat) encRat) encRat := by
  have h : ComputableInPolyTime (fun p : List ℚ × ℚ =>
      ((p.2 :: p.1).filter (fun x => (p.2 :: p.1).all (fun y => decide (x ≤ y)))).head?.getD p.2)
      (encPair (encList encRat) encRat) encRat := by fun_prop
  convert h using 1; funext p; exact foldl_min_eq _ _
@[fun_prop] theorem fmaxQ_pt' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => (f a).foldl max (g a)) input encRat :=
  fmaxQ_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem fminQ_pt' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => (f a).foldl min (g a)) input encRat :=
  fminQ_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem ceilToNat_pt : ComputableInPolyTime (fun q : ℚ => ⌈q⌉.toNat) encRat encNat := by
  have h : ComputableInPolyTime (fun q : ℚ => (0 - ⌊-q⌋).toNat) encRat encNat :=
    intBin_toNat.comp (intBin_sub.comp ((const (0 : ℤ)).prod (rat_floor' (rat_neg' id'))))
  convert h using 1
  funext q
  simp [Int.floor_neg]
@[fun_prop] theorem ceilToNat_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a => ⌈f a⌉.toNat) input encNat := ceilToNat_pt.comp hf
@[fun_prop] theorem nE_pt : ComputableInPolyTime Inp.nE encInp encUnary := by
  unfold Inp.nE Inp.E; fun_prop
@[fun_prop] theorem nEB_pt : ComputableInPolyTime Inp.nE encInp encNat :=
  unary_to_binary.comp nE_pt
@[fun_prop] theorem dim_pt : ComputableInPolyTime Inp.dim encInp encUnary := by
  unfold Inp.dim; fun_prop
@[fun_prop] theorem dsum_pt : ComputableInPolyTime dsum encInp encRat := by
  unfold dsum Inp.C Comm.dem; fun_prop
@[fun_prop] theorem cY_pt : ComputableInPolyTime cY encInp encRat := by
  unfold cY Inp.E; fun_prop
theorem cQ_cast (I : Inp) : (cQ I : ℚ) = (I.E.map (fun e => (e.g.den : ℚ))).prod := by
  unfold cQ; push_cast; simp [List.map_map, Function.comp_def]
@[fun_prop] theorem cQq_pt : ComputableInPolyTime (fun I => (cQ I : ℚ)) encInp encRat := by
  have h : ComputableInPolyTime (fun I : Inp => (I.E.map (fun e => (e.g.den : ℚ))).prod) encInp encRat := by
    unfold Inp.E Edge.g; fun_prop
  convert h using 1; funext I; exact cQ_cast I
@[fun_prop] theorem cM_pt : ComputableInPolyTime cM encInp encRat := by
  unfold cM Inp.E; fun_prop
@[fun_prop] theorem chmin_pt : ComputableInPolyTime chmin encInp encRat := by
  unfold chmin Inp.E Inp.B; fun_prop
@[fun_prop] theorem chmax_pt : ComputableInPolyTime chmax encInp encRat := by
  unfold chmax Inp.E Edge.g; fun_prop
@[fun_prop] theorem crad_pt : ComputableInPolyTime crad encInp encRat := by
  unfold crad; fun_prop
@[fun_prop] theorem cTlow_pt : ComputableInPolyTime cTlow encInp encRat := by
  unfold cTlow; fun_prop
@[fun_prop] theorem ca0_pt : ComputableInPolyTime ca0 encInp (encList encRat) := by
  unfold ca0; fun_prop
@[fun_prop] theorem cR_pt : ComputableInPolyTime cR encInp encNat := by
  unfold cR; fun_prop
@[fun_prop] theorem cm0_pt : ComputableInPolyTime cm0 encInp encRat := by
  unfold cm0 Inp.E Edge.sl; fun_prop
@[fun_prop] theorem cDelta_ptP : ComputableInPolyTime cDelta encInp encNat := cDelta_pt0
theorem cR2_pt : ComputableInPolyTime (fun I => (cR I : ℚ) ^ 2) encInp encRat := by
  have h : ComputableInPolyTime (fun I => (cR I : ℚ)) encInp encRat := rat_natCast' cR_pt
  exact rat_sq' h
theorem cD4_pt : ComputableInPolyTime (fun I => (cDelta I : ℚ) ^ 4) encInp encRat := by
  have h : ComputableInPolyTime (fun I => (cDelta I : ℚ)) encInp encRat := rat_natCast' cDelta_ptP
  have h2 := rat_sq' (rat_sq' h)
  convert h2 using 1; funext I; ring
def cjX (I : Inp) : ℚ := 32 * (cR I : ℚ) ^ 2 * (cDelta I : ℚ) ^ 4 / (crad I * cm0 I) +
    8 * (cR I : ℚ) ^ 2 / crad I
@[fun_prop] theorem cjX_pt : ComputableInPolyTime cjX encInp encRat := by
  have h := rat_add' (rat_div' (rat_mul' (rat_mul' (const (32 : ℚ)) cR2_pt) cD4_pt)
    (rat_mul' crad_pt cm0_pt)) (rat_div' (rat_mul' (const (8 : ℚ)) cR2_pt) crad_pt)
  exact h.of_enc_eq fun I => rfl
def cjS (I : Inp) : ℕ := Nat.size (⌈cjX I⌉).toNat
@[fun_prop] theorem cjS_pt : ComputableInPolyTime cjS encInp encUnary :=
  binary_size.comp (ceilToNat_pt' cjX_pt)
@[fun_prop] theorem cj_pt : ComputableInPolyTime cj encInp encUnary := by
  have h : ComputableInPolyTime (fun I => cjS I + 1) encInp encUnary := by fun_prop
  exact h.of_enc_eq fun I => rfl
@[fun_prop] theorem cN_pt : ComputableInPolyTime cN encInp encUnary := by
  unfold cN; fun_prop
@[fun_prop] theorem cp_pt : ComputableInPolyTime cp encInp encUnary := by
  unfold cp; fun_prop
def cWa (I : Inp) : ℕ := ⌈((ca0 I).map (fun v => |v|)).sum⌉.toNat
@[fun_prop] theorem cWa_pt : ComputableInPolyTime cWa encInp encNat := by
  unfold cWa; fun_prop
def cWb (I : Inp) : ℕ := cR I * cR I
@[fun_prop] theorem cWb_pt : ComputableInPolyTime cWb encInp encNat := by
  unfold cWb; fun_prop
def cWc (I : Inp) : ℕ := 2 ^ cN I
@[fun_prop] theorem cWc_pt : ComputableInPolyTime cWc encInp encNat := by
  have h := ComputableInPolyTime.comp (g := cN) binary_two_pow cN_pt
  exact h.of_enc_eq fun I => rfl
theorem cW_eq (I : Inp) : cW I = cWa I + cWb I * cWc I + 1 := by
  unfold cW cWa cWb cWc; ring
@[fun_prop] theorem cW_pt : ComputableInPolyTime cW encInp encNat := by
  have ha := binary_add.comp (cWa_pt.prod (binary_mul' cWb_pt cWc_pt))
  have h1 : ComputableInPolyTime (fun _ : Inp => (1 : ℕ)) encInp encNat := by fun_prop
  have hb := binary_add.comp (ha.prod h1)
  refine hb.of_enc_eq fun I => ?_
  rw [cW_eq]; rfl
theorem sqrtStep_growth (n t m : ℕ) : (encNat (sqrtStep n t m)).length ≤ (encNat t).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  unfold sqrtStep
  split_ifs
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega
abbrev eS := encPair (encPair (encPair encNat encUnary) encNat) encUnary
theorem sqrtStep_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => sqrtStep p.1.1.1 p.1.2 p.2) eS encNat := by
  have h1 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2 + 1) eS encNat := by
    fun_prop
  have h0 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2) eS encNat := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (2 * p.1.2 + 1) ^ 2) eS encNat :=
    ComputableTidilyInPolyTime.binary_pow' h1 (ComputableTidilyInPolyTime.const 2)
  have h3 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.2) eS encUnary := by
    fun_prop
  have h4 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) eS encNat := by
    fun_prop
  have h5 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 / 2 ^ (2 * p.2)) eS
      encNat :=
    ComputableTidilyInPolyTime.binary_div' h4 (ComputableTidilyInPolyTime.binary_two_pow.comp h3)
  exact .of_tidy (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' h2 h5) h1 h0)
theorem sqrtR_pt : ComputableInPolyTime (fun p : ℕ × ℕ => sqrtR p.1 p.2) (encPair encNat encUnary) encNat := by
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).reverse) (encPair encNat encUnary)
      (encList encUnary) := by
    fun_prop
  unfold sqrtR
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (par := id)
    (step := fun (p : ℕ × ℕ) t m => sqrtStep p.1 t m) id' hl (const 0) sqrtStep_pt
    (growth := fun _ => 1) (.const 1) (fun x state value _ => sqrtStep_growth _ _ _)
@[fun_prop] theorem sqrtR_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => sqrtR (f a) (g a)) input encNat :=
  sqrtR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem toNat_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => (f a).toNat) input encNat :=
  intBin_toNat.comp hf
theorem four_pow (P : ℕ) : (4 : ℚ) ^ P = 2 ^ (2 * P) := by
  rw [pow_mul]; norm_num
theorem sqrtFloor_pt : ComputableInPolyTime (fun p : ℕ × ℚ => sqrtFloor p.1 p.2)
    (encPair encUnary encRat) encRat := by
  have h : ComputableInPolyTime (fun p : ℕ × ℚ =>
      (sqrtR (⌊p.2 * 2 ^ (2 * p.1)⌋).toNat (⌊p.2 * 2 ^ (2 * p.1)⌋).toNat.size : ℚ) / 2 ^ p.1)
      (encPair encUnary encRat) encRat := by fun_prop
  refine h.of_enc_eq fun p => ?_
  simp only [sqrtFloor, four_pow]
@[fun_prop] theorem sqrtFloor_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => sqrtFloor (f a) (g a)) input encRat :=
  sqrtFloor_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem dyRound_pt : ComputableInPolyTime (fun p : ℕ × ℚ => dyRound p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold dyRound; fun_prop
@[fun_prop] theorem dyRound_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => dyRound (f a) (g a)) input encRat :=
  dyRound_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
theorem clampQ_pt : ComputableInPolyTime (fun p : ℕ × ℚ => clampQ p.1 p.2)
    (encPair encNat encRat) encRat := by
  unfold clampQ; fun_prop
@[fun_prop] theorem clampQ_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => clampQ (f a) (g a)) input encRat :=
  clampQ_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
abbrev encM : List (List ℚ) ↪ List Bool := encList (encList encRat)
theorem getE_pt : ComputableInPolyTime (fun p : List (List ℚ) × ℕ × ℕ => getE p.1 p.2.1 p.2.2)
    (encPair encM (encPair encUnary encUnary)) encRat := by
  unfold getE; fun_prop
@[fun_prop] theorem getE_pt' {α : Type} {input : α ↪ List Bool} {M : α → List (List ℚ)} {f g : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => getE (M a) (f a) (g a)) input encRat :=
  getE_pt.comp (g := fun a => (M a, f a, g a)) (hM.prod (hf.prod hg))
theorem getV_pt : ComputableInPolyTime (fun p : List ℚ × ℕ => getV p.1 p.2)
    (encPair (encList encRat) encUnary) encRat := by
  unfold getV; fun_prop
@[fun_prop] theorem getV_pt' {α : Type} {input : α ↪ List Bool} {M : α → List ℚ} {f : α → ℕ}
    (hM : ComputableInPolyTime M input (encList encRat))
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => getV (M a) (f a)) input encRat :=
  getV_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)
theorem mulV_pt : ComputableInPolyTime (fun p : ℕ × List (List ℚ) × List ℚ => mulV p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encM (encList encRat))) (encList encRat) := by
  unfold mulV mkV; fun_prop
@[fun_prop] theorem mulV_pt' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {M : α → List (List ℚ)}
    {f : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => mulV (n a) (M a) (f a)) input (encList encRat) :=
  mulV_pt.comp (g := fun a => (n a, M a, f a)) (hn.prod (hM.prod hf))
theorem quadV_pt : ComputableInPolyTime (fun p : ℕ × List (List ℚ) × List ℚ => quadV p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encM (encList encRat))) encRat := by
  unfold quadV; fun_prop
@[fun_prop] theorem quadV_pt' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {M : α → List (List ℚ)}
    {f : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => quadV (n a) (M a) (f a)) input encRat :=
  quadV_pt.comp (g := fun a => (n a, M a, f a)) (hn.prod (hM.prod hf))
abbrev encStepIn := encPair (encPair encUnary (encPair encUnary encNat))
  (encPair (encList encRat) (encPair encM (encList encRat)))
theorem ellStep_pt : ComputableInPolyTime
    (fun q : (ℕ × ℕ × ℕ) × (List ℚ × List (List ℚ) × List ℚ) =>
      ellStep q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2) encStepIn
    (encPair (encList encRat) encM) := by
  unfold ellStep mkV mk; fun_prop
@[fun_prop] theorem ellStep1_pt' {α : Type} {input : α ↪ List Bool} {n p W : α → ℕ} {x a : α → List ℚ}
    {A : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hp : ComputableInPolyTime p input encUnary)
    (hW : ComputableInPolyTime W input encNat) (hx : ComputableInPolyTime x input (encList encRat))
    (hA : ComputableInPolyTime A input encM) (ha : ComputableInPolyTime a input (encList encRat)) :
    ComputableInPolyTime (fun z => (ellStep (n z) (p z) (W z) (x z) (A z) (a z)).1) input (encList encRat) :=
  (fst _ _).comp (ellStep_pt.comp (g := fun z => ((n z, p z, W z), (x z, A z, a z)))
    ((hn.prod (hp.prod hW)).prod (hx.prod (hA.prod ha))))
@[fun_prop] theorem ellStep2_pt' {α : Type} {input : α ↪ List Bool} {n p W : α → ℕ} {x a : α → List ℚ}
    {A : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hp : ComputableInPolyTime p input encUnary)
    (hW : ComputableInPolyTime W input encNat) (hx : ComputableInPolyTime x input (encList encRat))
    (hA : ComputableInPolyTime A input encM) (ha : ComputableInPolyTime a input (encList encRat)) :
    ComputableInPolyTime (fun z => (ellStep (n z) (p z) (W z) (x z) (A z) (a z)).2) input encM :=
  (snd _ _).comp (ellStep_pt.comp (g := fun z => ((n z, p z, W z), (x z, A z, a z)))
    ((hn.prod (hp.prod hW)).prod (hx.prod (hA.prod ha))))
theorem cutOf_eq (n : ℕ) (o : Option (List ℚ)) :
    cutOf n o = if o.isSome then (o.getD []).map (fun v => -v) else unitVec n (n - 1) 1 := by
  cases o <;> rfl
theorem cutOf_pt : ComputableInPolyTime (fun p : ℕ × Option (List ℚ) => cutOf p.1 p.2)
    (encPair encUnary (encOption (encList encRat))) (encList encRat) := by
  have h : ComputableInPolyTime (fun p : ℕ × Option (List ℚ) =>
      if p.2.isSome then (p.2.getD []).map (fun v => -v) else unitVec p.1 (p.1 - 1) 1)
      (encPair encUnary (encOption (encList encRat))) (encList encRat) := by
    unfold unitVec mkV; fun_prop
  refine h.of_enc_eq fun p => ?_
  rw [cutOf_eq]
@[fun_prop] theorem cutOf_pt' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {o : α → Option (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (ho : ComputableInPolyTime o input (encOption (encList encRat))) :
    ComputableInPolyTime (fun a => cutOf (n a) (o a)) input (encList encRat) :=
  cutOf_pt.comp (g := fun a => (n a, o a)) (hn.prod ho)
theorem bestUpd_eq (n : ℕ) (o : Option (List ℚ)) (z : List ℚ) (best : Option (List ℚ)) :
    bestUpd n o z best = if o.isSome then best else
      some (if (best.isSome && decide (¬ getV (best.getD []) (n - 1) < getV z (n - 1))) then best.getD []
        else z) := by
  unfold bestUpd
  cases o with
  | some _ => rfl
  | none =>
    cases best with
    | none => rfl
    | some b =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.isSome_some,
        Option.getD_some, Bool.true_and, _root_.decide_not]
      split_ifs with h1 h2 h2 <;> simp_all
theorem bestUpd_pt : ComputableInPolyTime
    (fun p : ℕ × Option (List ℚ) × List ℚ × Option (List ℚ) => bestUpd p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair (encOption (encList encRat)) (encPair (encList encRat) (encOption (encList encRat)))))
    (encOption (encList encRat)) := by
  have h : ComputableInPolyTime
      (fun p : ℕ × Option (List ℚ) × List ℚ × Option (List ℚ) => if p.2.1.isSome then p.2.2.2 else
        some (if (p.2.2.2.isSome && decide (¬ getV (p.2.2.2.getD []) (p.1 - 1) < getV p.2.2.1 (p.1 - 1)))
          then p.2.2.2.getD [] else p.2.2.1))
      (encPair encUnary (encPair (encOption (encList encRat)) (encPair (encList encRat) (encOption (encList encRat)))))
      (encOption (encList encRat)) := by fun_prop
  refine h.of_enc_eq fun p => ?_
  rw [bestUpd_eq]
@[fun_prop] theorem bestUpd_pt' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {o b : α → Option (List ℚ)}
    {z : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (ho : ComputableInPolyTime o input (encOption (encList encRat)))
    (hz : ComputableInPolyTime z input (encList encRat)) (hb : ComputableInPolyTime b input (encOption (encList encRat))) :
    ComputableInPolyTime (fun a => bestUpd (n a) (o a) (z a) (b a)) input (encOption (encList encRat)) :=
  bestUpd_pt.comp (g := fun a => (n a, o a, z a, b a)) (hn.prod (ho.prod (hz.prod hb)))
@[fun_prop] theorem oracle_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input encInp) (hg : ComputableInPolyTime g input (encList encRat)) :
    ComputableInPolyTime (fun a => oracle (f a) (g a)) input (encOption (encList encRat)) :=
  oracle_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
abbrev encPar : Inp × ℕ × ℕ × ℕ ↪ List Bool := encPair encInp (encPair encUnary (encPair encUnary encNat))
abbrev encES : EState ↪ List Bool := encPair (encList encRat) (encPair encM (encOption (encList encRat)))
def stepF (q : Inp × ℕ × ℕ × ℕ) (s : EState) : EState := ellIterG q.2.1 q.2.2.1 q.2.2.2 (oracle q.1) s
theorem stepF_pt : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => stepF q.1 q.2)
    (encPair encPar encES) encES := by
  have hn : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.1.2.1) (encPair encPar encES) encUnary := by fun_prop
  have hp : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.1.2.2.1) (encPair encPar encES) encUnary := by fun_prop
  have hW : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.1.2.2.2) (encPair encPar encES) encNat := by fun_prop
  have hI : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.1.1) (encPair encPar encES) encInp := by fun_prop
  have hx : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.2.1) (encPair encPar encES) (encList encRat) := by fun_prop
  have hA : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.2.2.1) (encPair encPar encES) encM := by fun_prop
  have hb : ComputableInPolyTime (fun q : (Inp × ℕ × ℕ × ℕ) × EState => q.2.2.2) (encPair encPar encES) (encOption (encList encRat)) := by fun_prop
  have ho := oracle_pt' hI hx
  have hc := cutOf_pt' hn ho
  have h1 := ellStep1_pt' hn hp hW hx hA hc
  have h2 := ellStep2_pt' hn hp hW hx hA hc
  have h3 := bestUpd_pt' hn ho hx hb
  exact (h1.prod (h2.prod h3)).of_enc_eq fun q => rfl
def small (b : ℕ) (q : ℚ) : Prop := |q| ≤ 2 ^ b ∧ (q.den : ℚ) ≤ 2 ^ b
theorem encRat_length (q : ℚ) : (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have h : ∀ n, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h, h2]
  ring
theorem small_len {b : ℕ} {q : ℚ} (h : small b q) : (encRat q).length ≤ 5 * b + 6 := by
  obtain ⟨h1, h2⟩ := h
  have hden : q.den ≤ 2 ^ b := by exact_mod_cast h2
  have hnum : q.num.natAbs ≤ 2 ^ b * 2 ^ b := by
    have e : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
      simp
    have : (q.num.natAbs : ℚ) ≤ 2 ^ b * 2 ^ b := by
      rw [e]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast this
  have s1 : q.den.size ≤ b + 1 := by
    rw [Nat.size_le]; calc q.den ≤ 2 ^ b := hden
      _ < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have s2 : q.num.natAbs.size ≤ 2 * b + 1 := by
    rw [Nat.size_le]; calc q.num.natAbs ≤ 2 ^ b * 2 ^ b := hnum
      _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (2 * b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [encRat_length]; omega
theorem small_zero (b : ℕ) : small b 0 := by
  refine ⟨by simp, ?_⟩
  simp; exact one_le_pow₀ (by norm_num)
theorem small_natCast {b W : ℕ} (hW : W ≤ 2 ^ b) (s : ℚ) (hs : s = W ∨ s = -(W : ℚ)) : small b s := by
  have hW' : (W : ℚ) ≤ 2 ^ b := by exact_mod_cast hW
  rcases hs with rfl | rfl
  · refine ⟨by simpa using hW', ?_⟩
    simp; exact one_le_pow₀ (by norm_num)
  · refine ⟨by simpa using hW', ?_⟩
    have : (-(W : ℚ)).den = 1 := by
      rw [show (-(W : ℚ)) = ((-(W : ℤ) : ℤ) : ℚ) by push_cast; rfl]; exact Rat.den_intCast _
    rw [this]; simp; exact one_le_pow₀ (by norm_num)
theorem den_grid (z : ℤ) (P : ℕ) : (((z : ℚ) / 2 ^ P).den : ℕ) ≤ 2 ^ P := by
  have h := Rat.den_dvd z ((2 ^ P : ℕ) : ℤ)
  have e : (z : ℚ) / 2 ^ P = Rat.divInt z ((2 ^ P : ℕ) : ℤ) := by
    rw [← Rat.intCast_div_eq_divInt]; push_cast; rfl
  rw [e]
  have : ((Rat.divInt z ((2 ^ P : ℕ) : ℤ)).den : ℤ) ≤ ((2 ^ P : ℕ) : ℤ) :=
    Int.le_of_dvd (by positivity) h
  exact_mod_cast this
theorem small_clamp {b W P : ℕ} (hW : W ≤ 2 ^ b) (hP : P ≤ b) (v : ℚ) :
    small b (clampQ W (dyRound P v)) := by
  have hW' : (W : ℚ) ≤ 2 ^ b := by exact_mod_cast hW
  have hPb : (2 : ℚ) ^ P ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hP
  unfold clampQ
  rcases max_choice (-(W : ℚ)) (min (W : ℚ) (dyRound P v)) with h | h <;> rw [h]
  · exact small_natCast hW _ (Or.inr rfl)
  · rcases min_choice (W : ℚ) (dyRound P v) with h' | h' <;> rw [h']
    · exact small_natCast hW _ (Or.inl rfl)
    · have l1 := max_eq_right_iff.mp h
      have l2 := min_eq_right_iff.mp h'
      rw [h'] at l1
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      have := den_grid ⌊v * 2 ^ P⌋ P
      unfold dyRound
      calc (((⌊v * 2 ^ P⌋ : ℚ) / 2 ^ P).den : ℚ) ≤ ((2 ^ P : ℕ) : ℚ) := by exact_mod_cast this
        _ ≤ 2 ^ b := by push_cast; exact hPb
def BL (d E : ℕ) (l : List ℚ) : Prop := l.length ≤ d ∧ ∀ q ∈ l, (encRat q).length ≤ E
def BM (d E : ℕ) (M : List (List ℚ)) : Prop := M.length ≤ d ∧ ∀ r ∈ M, BL d E r
theorem BL_len {d E : ℕ} {l : List ℚ} (h : BL d E l) : (encList encRat l).length ≤ d * (2 * E + 1) :=
  (length_encList_le _ _ h.2).trans (Nat.mul_le_mul_right _ h.1)
theorem BM_len {d E : ℕ} {M : List (List ℚ)} (h : BM d E M) :
    (encM M).length ≤ d * (2 * (d * (2 * E + 1)) + 1) :=
  (length_encList_le _ _ (fun r hr => BL_len (h.2 r hr))).trans (Nat.mul_le_mul_right _ h.1)
theorem encLen_gen {β : Type} (enc : β ↪ List Bool) (f : Inp → β) (hf : ComputableInPolyTime f encInp enc) :
    ComputableInPolyTime (fun I => (enc (f I)).length) encInp encUnary :=
  (encoding_length enc).comp hf
@[irreducible] def cWs (I : Inp) : ℕ := (encNat (cW I)).length
theorem cWs_pt : ComputableInPolyTime cWs encInp encUnary := by
  unfold cWs; exact encLen_gen encNat cW cW_pt
@[irreducible] def bb (I : Inp) : ℕ := cWs I + cp I + 1
@[irreducible] def EE (I : Inp) : ℕ := 5 * bb I + 6 + (encList encRat (ca0 I)).length + (encRat ((cR I : ℚ) ^ 2)).length
@[irreducible] def DD (I : Inp) : ℕ := I.dim + (ca0 I).length
theorem bb_pt : ComputableInPolyTime bb encInp encUnary := by
  have h1 := cWs_pt
  have h : ComputableInPolyTime (fun I => cWs I + cp I + 1) encInp encUnary := by fun_prop
  unfold bb
  exact h
theorem EE_pt : ComputableInPolyTime EE encInp encUnary := by
  have h1 := bb_pt
  have h2 := encLen_gen (encList encRat) ca0 ca0_pt
  have h3 := encLen_gen encRat (fun I => (cR I : ℚ) ^ 2) cR2_pt
  unfold EE; fun_prop
theorem DD_pt : ComputableInPolyTime DD encInp encUnary := by
  have h2 : ComputableInPolyTime (fun I => (ca0 I).length) encInp encUnary :=
    (length_list _).comp ca0_pt
  unfold DD; fun_prop
theorem W_le (I : Inp) : cW I ≤ 2 ^ bb I := by
  have := Nat.lt_size_self (cW I)
  have e : cWs I = (cW I).size := by unfold cWs; simp only [encNat_apply, Nat.size_eq_bits_len]
  have h2 : 2 ^ (cW I).size ≤ 2 ^ bb I := Nat.pow_le_pow_right (by norm_num) (by unfold bb; omega)
  omega
theorem clamp_le (I : Inp) (v : ℚ) : (encRat (clampQ (cW I) (dyRound (cp I + 1) v))).length ≤ EE I := by
  have := small_len (small_clamp (W_le I) (by unfold bb; omega : cp I + 1 ≤ bb I) v)
  unfold EE; omega
def Inv (I : Inp) (s : EState) : Prop :=
  BL (DD I) (EE I) s.1 ∧ BM (DD I) (EE I) s.2.1 ∧ ∀ l, s.2.2 = some l → BL (DD I) (EE I) l
theorem Inv_init (I : Inp) : Inv I (initStateG I.dim (cR I) (ca0 I)) := by
  have h0 : (encRat 0).length ≤ EE I := by
    have := small_len (small_zero (bb I)); unfold EE; omega
  unfold Inv initStateG
  refine ⟨⟨by show (ca0 I).length ≤ DD I; unfold DD; omega, fun q hq => ?_⟩, ⟨by simp [mk, DD], fun r hr => ?_⟩, by simp⟩
  · have h1 := sum_length_le_length_encList encRat (ca0 I)
    have h2 : (encRat q).length ≤ ((ca0 I).map fun a => (encRat a).length).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)
    unfold EE; omega
  · simp only [mk, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    refine ⟨by simp [DD], fun q hq => ?_⟩
    simp only [List.mem_map] at hq
    obtain ⟨j, _, rfl⟩ := hq
    split_ifs
    · unfold EE; omega
    · exact h0
theorem bestUpd_cases (n : ℕ) (o : Option (List ℚ)) (z : List ℚ) (best : Option (List ℚ)) :
    bestUpd n o z best = best ∨ bestUpd n o z best = some z := by
  unfold bestUpd
  split_ifs
  · exact Or.inl rfl
  · cases best with
    | none => exact Or.inr rfl
    | some b =>
      dsimp only
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
theorem Inv_step (I : Inp) (s : EState) (h : Inv I s) :
    Inv I (stepF (I, I.dim, cp I, cW I) s) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold stepF ellIterG
  dsimp only
  refine ⟨⟨?_, fun q hq => ?_⟩, ⟨?_, fun r hr => ?_⟩, fun l hl => ?_⟩
  · unfold ellStep; simp [mkV, DD]
  · unfold ellStep at hq
    simp only [mkV, List.mem_map] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact clamp_le I _
  · unfold ellStep; simp [mk, DD]
  · unfold ellStep at hr
    simp only [mk, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    refine ⟨by simp [DD], fun q hq => ?_⟩
    simp only [List.mem_map] at hq
    obtain ⟨j, _, rfl⟩ := hq
    exact clamp_le I _
  · rcases bestUpd_cases I.dim (oracle I s.1) s.1 s.2.2 with e | e <;> rw [e] at hl
    · exact h3 l hl
    · cases hl; exact h1
@[irreducible] def SS (I : Inp) : ℕ :=
  2 * (DD I * (2 * EE I + 1)) + 1 +
    (2 * (DD I * (2 * (DD I * (2 * EE I + 1)) + 1)) + 1 + (1 + DD I * (2 * EE I + 1)))
theorem Inv_size (I : Inp) (s : EState) (h : Inv I s) : (encES s).length ≤ SS I := by
  have h1 := BL_len h.1
  have h2 := BM_len h.2.1
  have h3 : (encOption (encList encRat) s.2.2).length ≤ 1 + DD I * (2 * EE I + 1) := by
    cases e : s.2.2 with
    | none => simp
    | some l =>
      rw [encOption_some, List.length_cons]
      have := BL_len (h.2.2 l e); omega
  simp only [encES, length_encPair, SS]
  omega
theorem SS_pb : PolyBounded (fun I => (encInp I).length) SS := by
  have h1 := EE_pt
  have h2 := DD_pt
  have h : ComputableInPolyTime SS encInp encUnary := by unfold SS; fun_prop
  exact h.polyBounded
theorem init_pt : ComputableInPolyTime (fun I => initStateG I.dim (cR I) (ca0 I)) encInp encES := by
  have h1 := cR2_pt
  have h2 := ca0_pt
  unfold initStateG mk; fun_prop
theorem iter_pt : ComputableInPolyTime
    (fun I => (stepF (I, I.dim, cp I, cW I))^[cN I] (initStateG I.dim (cR I) (ca0 I))) encInp encES :=
  (iterateWith_spec (par := fun I : Inp => (I, I.dim, cp I, cW I)) (step := stepF)
    (encPar := encPar) (id'.prod (dim_pt.prod (cp_pt.prod cW_pt))) cN_pt init_pt stepF_pt
    (fun I _ s => Inv I s) (fun I => Inv_init I) (fun I _ s _ h => Inv_step I s h)
    SS_pb (fun I _ s _ h => Inv_size I s h)).1
theorem ellRun_pt0 : ComputableInPolyTime ellRun encInp (encList Encoding.encRat) := by
  have h := optionGetDWithInput ((snd _ _).comp ((snd _ _).comp iter_pt)) ca0_pt
  exact h.of_enc_eq fun I => rfl
end CPT2.PT2
namespace CPT2
theorem cDelta_pt : ComputableInPolyTime cDelta encInp encNat := PT2.cDelta_pt0
theorem ellRun_pt : ComputableInPolyTime ellRun encInp (encList Encoding.encRat) := PT2.ellRun_pt0
theorem compress_pt : ComputableInPolyTime compress encInpB encInp := PT2.compress_pt0
end CPT2
end

section
namespace CPT2.MAINPT
open CPT2 Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
theorem fopt_pt : ComputableInPolyTime fopt
    (encPair (encList (encPair (encList Encoding.encRat) Encoding.encRat)) (encList Encoding.encRat))
    (encPair encUnary (encList Encoding.encRat)) := by
  obtain ⟨_, _, h, -⟩ := Classical.choose_spec IntConeFPT.lp_oracle_toolkit
  exact h
@[fun_prop] theorem fopt_pt' {α : Type} {input : α ↪ List Bool} {f : α → List (List ℚ × ℚ)}
    {g : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList (encPair (encList Encoding.encRat) Encoding.encRat)))
    (hg : ComputableInPolyTime g input (encList Encoding.encRat)) :
    ComputableInPolyTime (fun a => fopt (f a, g a)) input (encPair encUnary (encList Encoding.encRat)) :=
  fopt_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem einv_pt' {α : Type} {input : α ↪ List Bool} {f : α → Edge} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encEdge) (hg : ComputableInPolyTime g input Encoding.encRat) :
    ComputableInPolyTime (fun a => einv (f a) (g a)) input Encoding.encRat :=
  einv_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem ecost_pt' {α : Type} {input : α ↪ List Bool} {f : α → Edge} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encEdge) (hg : ComputableInPolyTime g input Encoding.encRat) :
    ComputableInPolyTime (fun a => ecost (f a) (g a)) input Encoding.encRat :=
  ecost_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem ratRound_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input Encoding.encRat) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a => ProperEqExtensive.PPADRed.ratRound (f a) (g a)) input
      Encoding.encRat :=
  ProperEqExtensive.PPADRed.ratRound_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem ellRun_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (hf : ComputableInPolyTime f input encInp) :
    ComputableInPolyTime (fun a => ellRun (f a)) input (encList Encoding.encRat) :=
  ellRun_pt.comp hf
@[fun_prop] theorem cDelta_pt' {α : Type} {input : α ↪ List Bool} {f : α → Inp}
    (hf : ComputableInPolyTime f input encInp) :
    ComputableInPolyTime (fun a => cDelta (f a)) input encNat :=
  cDelta_pt.comp hf
theorem loadsHat_pt : ComputableInPolyTime loadsHat encInp (encList Encoding.encRat) := by
  have hl : ComputableInPolyTime (fun I : Inp => List.range I.2.1.length) encInp (encList encUnary) := by
    fun_prop
  have he : ComputableInPolyTime (fun p : Inp × ℕ => p.1.2.1.getD p.2 default)
      (encPair encInp encUnary) encEdge := by fun_prop
  have hz : ComputableInPolyTime (fun p : Inp × ℕ => (ellRun p.1).getD p.2 0)
      (encPair encInp encUnary) Encoding.encRat := by fun_prop
  have hd : ComputableInPolyTime (fun p : Inp × ℕ => cDelta p.1)
      (encPair encInp encUnary) encNat := by fun_prop
  have hf : ComputableInPolyTime (fun p : Inp × ℕ => ProperEqExtensive.PPADRed.ratRound
      (einv (p.1.2.1.getD p.2 default) ((ellRun p.1).getD p.2 0)) (cDelta p.1))
      (encPair encInp encUnary) Encoding.encRat := ratRound_pt' (einv_pt' he hz) hd
  exact mapWithInput hl hf
abbrev encIL : Inp × List ℚ ↪ List Bool := encPair encInp (encList Encoding.encRat)
theorem t_nVar : ComputableInPolyTime (fun p : Inp × List ℚ => nVar p.1) encIL encUnary := by
  unfold nVar Inp.C Inp.nV; fun_prop
theorem t_row0 : ComputableInPolyTime (fun p : Inp × List ℚ =>
    (mkV (nVar p.1) (fun j => if j = 0 then -1 else 0), (0 : ℚ))) encIL
    (encPair (encList Encoding.encRat) Encoding.encRat) := by
  unfold mkV; have := t_nVar; fun_prop
abbrev encRow : List ℚ × ℚ ↪ List Bool := encPair (encList Encoding.encRat) Encoding.encRat
theorem iteN {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {a b : α → ℚ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encNat)
    (ha : ComputableInPolyTime a input Encoding.encRat) (hb : ComputableInPolyTime b input Encoding.encRat) :
    ComputableInPolyTime (fun x => if f x = g x then a x else b x) input Encoding.encRat := by
  have h := ite' (decide_eq' hf hg) ha hb
  simpa only [decide_eq_true_eq] using h
abbrev encQ3 := encPair (encPair (encPair encIL encUnary) encUnary) encUnary
theorem lpE_coef : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
    (if r.2 = 1 + r.1.1.2 * r.1.1.1.1.1 + (r.1.1.1.1.2.1.getD r.1.2 default).2.1 then (1:ℚ) else 0) -
      (if r.2 = 1 + r.1.1.2 * r.1.1.1.1.1 + (r.1.1.1.1.2.1.getD r.1.2 default).1 then 1 else 0) -
      (if r.2 = 0 then (r.1.1.1.1.2.1.getD r.1.2 default).2.2.2.2.2 else 0)) encQ3 Encoding.encRat := by
  have hj : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ => r.2) encQ3 encNat :=
    unary_to_binary.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      1 + r.1.1.2 * r.1.1.1.1.1) encQ3 encNat := unary_to_binary.comp (by fun_prop)
  have hE : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      r.1.1.1.1.2.1.getD r.1.2 default) encQ3 encEdge := by fun_prop
  have hhd : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      (r.1.1.1.1.2.1.getD r.1.2 default).2.1) encQ3 encNat := by fun_prop
  have htl : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      (r.1.1.1.1.2.1.getD r.1.2 default).1) encQ3 encNat := by fun_prop
  have hg : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      (r.1.1.1.1.2.1.getD r.1.2 default).2.2.2.2.2) encQ3 Encoding.encRat := by fun_prop
  have pv1 : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      1 + r.1.1.2 * r.1.1.1.1.1 + (r.1.1.1.1.2.1.getD r.1.2 default).2.1) encQ3 encNat :=
    ComputableInPolyTime.binary_add.comp (g := fun r => (_, _)) (h1.prod hhd)
  have pv2 : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      1 + r.1.1.2 * r.1.1.1.1.1 + (r.1.1.1.1.2.1.getD r.1.2 default).1) encQ3 encNat :=
    ComputableInPolyTime.binary_add.comp (g := fun r => (_, _)) (h1.prod htl)
  have c1 : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      if r.2 = 1 + r.1.1.2 * r.1.1.1.1.1 + (r.1.1.1.1.2.1.getD r.1.2 default).2.1 then (1:ℚ) else 0)
      encQ3 Encoding.encRat := iteN hj pv1 (const _) (const _)
  have c2 : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      if r.2 = 1 + r.1.1.2 * r.1.1.1.1.1 + (r.1.1.1.1.2.1.getD r.1.2 default).1 then (1:ℚ) else 0)
      encQ3 Encoding.encRat := iteN hj pv2 (const _) (const _)
  have c3 : ComputableInPolyTime (fun r : (((Inp × List ℚ) × ℕ) × ℕ) × ℕ =>
      if r.2 = 0 then (r.1.1.1.1.2.1.getD r.1.2 default).2.2.2.2.2 else 0)
      encQ3 Encoding.encRat := iteN hj (const 0) hg (const _)
  exact rat_sub' (rat_sub' c1 c2) c3
theorem lpE_row : ComputableInPolyTime (fun q : ((Inp × List ℚ) × ℕ) × ℕ =>
    ((List.range (1 + q.1.1.1.2.2.1.length * q.1.1.1.1)).map (fun j =>
      (if j = 1 + q.1.2 * q.1.1.1.1 + (q.1.1.1.2.1.getD q.2 default).2.1 then (1:ℚ) else 0) -
      (if j = 1 + q.1.2 * q.1.1.1.1 + (q.1.1.1.2.1.getD q.2 default).1 then 1 else 0) -
      (if j = 0 then (q.1.1.1.2.1.getD q.2 default).2.2.2.2.2 else 0)),
     ecost (q.1.1.1.2.1.getD q.2 default) (q.1.1.2.getD q.2 0)))
    (encPair (encPair encIL encUnary) encUnary) encRow := by
  have hn : ComputableInPolyTime (fun p : Inp × List ℚ => 1 + p.1.2.2.1.length * p.1.1) encIL
      encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun q : ((Inp × List ℚ) × ℕ) × ℕ => q.1.1)
      (encPair (encPair encIL encUnary) encUnary) encIL := by fun_prop
  have hl : ComputableInPolyTime (fun q : ((Inp × List ℚ) × ℕ) × ℕ =>
      List.range (1 + q.1.1.1.2.2.1.length * q.1.1.1.1)) (encPair (encPair encIL encUnary) encUnary)
      (encList encUnary) := unary_range' (hn.comp hq)
  have hm := mapWithInput (f := fun (q : ((Inp × List ℚ) × ℕ) × ℕ) (j : ℕ) =>
      (if j = 1 + q.1.2 * q.1.1.1.1 + (q.1.1.1.2.1.getD q.2 default).2.1 then (1:ℚ) else 0) -
      (if j = 1 + q.1.2 * q.1.1.1.1 + (q.1.1.1.2.1.getD q.2 default).1 then 1 else 0) -
      (if j = 0 then (q.1.1.1.2.1.getD q.2 default).2.2.2.2.2 else 0)) hl lpE_coef
  have he : ComputableInPolyTime (fun q : ((Inp × List ℚ) × ℕ) × ℕ =>
      ecost (q.1.1.1.2.1.getD q.2 default) (q.1.1.2.getD q.2 0))
      (encPair (encPair encIL encUnary) encUnary) Encoding.encRat := by
    have h1 : ComputableInPolyTime (fun q : ((Inp × List ℚ) × ℕ) × ℕ =>
        q.1.1.1.2.1.getD q.2 default) (encPair (encPair encIL encUnary) encUnary) encEdge := by fun_prop
    have h2 : ComputableInPolyTime (fun q : ((Inp × List ℚ) × ℕ) × ℕ =>
        q.1.1.2.getD q.2 0) (encPair (encPair encIL encUnary) encUnary) Encoding.encRat := by fun_prop
    exact ecost_pt' h1 h2
  exact hm.prod he
theorem lpE : ComputableInPolyTime (fun p : Inp × List ℚ =>
    (List.range p.1.2.2.1.length).flatMap (fun i => (List.range p.1.2.1.length).map (fun k =>
      ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
        (if j = 1 + i * p.1.1 + (p.1.2.1.getD k default).2.1 then (1:ℚ) else 0) -
        (if j = 1 + i * p.1.1 + (p.1.2.1.getD k default).1 then 1 else 0) -
        (if j = 0 then (p.1.2.1.getD k default).2.2.2.2.2 else 0)),
       ecost (p.1.2.1.getD k default) (p.2.getD k 0))))) encIL (encList encRow) := by
  have hl : ComputableInPolyTime (fun p : Inp × List ℚ => List.range p.1.2.2.1.length) encIL
      (encList encUnary) := by fun_prop
  have hl2 : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ => List.range q.1.1.2.1.length)
      (encPair encIL encUnary) (encList encUnary) := by fun_prop
  have hm := mapWithInput (f := fun (q : (Inp × List ℚ) × ℕ) (k : ℕ) =>
      ((List.range (1 + q.1.1.2.2.1.length * q.1.1.1)).map (fun j =>
        (if j = 1 + q.2 * q.1.1.1 + (q.1.1.2.1.getD k default).2.1 then (1:ℚ) else 0) -
        (if j = 1 + q.2 * q.1.1.1 + (q.1.1.2.1.getD k default).1 then 1 else 0) -
        (if j = 0 then (q.1.1.2.1.getD k default).2.2.2.2.2 else 0)),
       ecost (q.1.1.2.1.getD k default) (q.1.2.getD k 0))) hl2 lpE_row
  exact flatMapWithInput hl hm
abbrev encQ2 := encPair (encPair encIL encUnary) encUnary
theorem lpS_coef (c : ℚ) : ComputableInPolyTime (fun r : ((Inp × List ℚ) × ℕ) × ℕ =>
    if r.2 = 1 + r.1.2 * r.1.1.1.1 + (r.1.1.1.2.2.1.getD r.1.2 default).1 then c else 0)
    encQ2 Encoding.encRat := by
  have hj : ComputableInPolyTime (fun r : ((Inp × List ℚ) × ℕ) × ℕ => r.2) encQ2 encNat :=
    unary_to_binary.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun r : ((Inp × List ℚ) × ℕ) × ℕ =>
      1 + r.1.2 * r.1.1.1.1) encQ2 encNat := unary_to_binary.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun r : ((Inp × List ℚ) × ℕ) × ℕ =>
      (r.1.1.1.2.2.1.getD r.1.2 default).1) encQ2 encNat := by fun_prop
  have pv : ComputableInPolyTime (fun r : ((Inp × List ℚ) × ℕ) × ℕ =>
      1 + r.1.2 * r.1.1.1.1 + (r.1.1.1.2.2.1.getD r.1.2 default).1) encQ2 encNat :=
    ComputableInPolyTime.binary_add.comp (g := fun r => (_, _)) (h1.prod hs)
  exact iteN hj pv (const _) (const _)
theorem lpS_vec (c : ℚ) : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ =>
    ((List.range (1 + q.1.1.2.2.1.length * q.1.1.1)).map (fun j =>
      if j = 1 + q.2 * q.1.1.1 + (q.1.1.2.2.1.getD q.2 default).1 then c else 0), (0:ℚ)))
    (encPair encIL encUnary) encRow := by
  have hn : ComputableInPolyTime (fun p : Inp × List ℚ => 1 + p.1.2.2.1.length * p.1.1) encIL
      encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ => q.1)
      (encPair encIL encUnary) encIL := by fun_prop
  have hl : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ =>
      List.range (1 + q.1.1.2.2.1.length * q.1.1.1)) (encPair encIL encUnary)
      (encList encUnary) := unary_range' (hn.comp hq)
  have hm := mapWithInput (f := fun (q : (Inp × List ℚ) × ℕ) (j : ℕ) =>
      if j = 1 + q.2 * q.1.1.1 + (q.1.1.2.2.1.getD q.2 default).1 then c else 0) hl (lpS_coef c)
  exact hm.prod (const _)
theorem lpS : ComputableInPolyTime (fun p : Inp × List ℚ =>
    (List.range p.1.2.2.1.length).flatMap (fun i =>
      [((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
          if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).1 then (1:ℚ) else 0), (0:ℚ)),
       ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
          if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).1 then (-1:ℚ) else 0), (0:ℚ))]))
    encIL (encList encRow) := by
  have hl : ComputableInPolyTime (fun p : Inp × List ℚ => List.range p.1.2.2.1.length) encIL
      (encList encUnary) := by fun_prop
  have h2 : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ =>
      [((List.range (1 + q.1.1.2.2.1.length * q.1.1.1)).map (fun j =>
          if j = 1 + q.2 * q.1.1.1 + (q.1.1.2.2.1.getD q.2 default).1 then (1:ℚ) else 0), (0:ℚ)),
       ((List.range (1 + q.1.1.2.2.1.length * q.1.1.1)).map (fun j =>
          if j = 1 + q.2 * q.1.1.1 + (q.1.1.2.2.1.getD q.2 default).1 then (-1:ℚ) else 0), (0:ℚ))])
      (encPair encIL encUnary) (encList encRow) :=
    cons' (lpS_vec 1) (cons' (lpS_vec (-1)) (const []))
  exact flatMapWithInput (f := fun (p : Inp × List ℚ) (i : ℕ) =>
      [((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
          if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).1 then (1:ℚ) else 0), (0:ℚ)),
       ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
          if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).1 then (-1:ℚ) else 0), (0:ℚ))]) hl h2
theorem lpL_inner : ComputableInPolyTime (fun s : ((Inp × List ℚ) × ℕ) × ℕ =>
    if s.1.2 = 1 + s.2 * s.1.1.1.1 + (s.1.1.1.2.2.1.getD s.2 default).2.1 then
      (s.1.1.1.2.2.1.getD s.2 default).2.2 else 0) encQ2 Encoding.encRat := by
  have hj : ComputableInPolyTime (fun s : ((Inp × List ℚ) × ℕ) × ℕ => s.1.2) encQ2 encNat :=
    unary_to_binary.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun s : ((Inp × List ℚ) × ℕ) × ℕ =>
      1 + s.2 * s.1.1.1.1) encQ2 encNat := unary_to_binary.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun s : ((Inp × List ℚ) × ℕ) × ℕ =>
      (s.1.1.1.2.2.1.getD s.2 default).2.1) encQ2 encNat := by fun_prop
  have hd : ComputableInPolyTime (fun s : ((Inp × List ℚ) × ℕ) × ℕ =>
      (s.1.1.1.2.2.1.getD s.2 default).2.2) encQ2 Encoding.encRat := by fun_prop
  have pv : ComputableInPolyTime (fun s : ((Inp × List ℚ) × ℕ) × ℕ =>
      1 + s.2 * s.1.1.1.1 + (s.1.1.1.2.2.1.getD s.2 default).2.1) encQ2 encNat :=
    ComputableInPolyTime.binary_add.comp (g := fun r => (_, _)) (h1.prod hs)
  exact iteN hj pv hd (const _)
theorem lpL_coef : ComputableInPolyTime (fun r : (Inp × List ℚ) × ℕ =>
    (if r.2 = 0 then r.1.1.2.2.2 else 0) -
      ((List.range r.1.1.2.2.1.length).map (fun i =>
        if r.2 = 1 + i * r.1.1.1 + (r.1.1.2.2.1.getD i default).2.1 then
          (r.1.1.2.2.1.getD i default).2.2 else 0)).sum) (encPair encIL encUnary) Encoding.encRat := by
  have hj : ComputableInPolyTime (fun r : (Inp × List ℚ) × ℕ => r.2) (encPair encIL encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hB : ComputableInPolyTime (fun r : (Inp × List ℚ) × ℕ => r.1.1.2.2.2) (encPair encIL encUnary)
      Encoding.encRat := by fun_prop
  have c1 : ComputableInPolyTime (fun r : (Inp × List ℚ) × ℕ => if r.2 = 0 then r.1.1.2.2.2 else 0)
      (encPair encIL encUnary) Encoding.encRat := iteN hj (const 0) hB (const _)
  have hl : ComputableInPolyTime (fun r : (Inp × List ℚ) × ℕ => List.range r.1.1.2.2.1.length)
      (encPair encIL encUnary) (encList encUnary) := by fun_prop
  have hm := mapWithInput (f := fun (r : (Inp × List ℚ) × ℕ) (i : ℕ) =>
      if r.2 = 1 + i * r.1.1.1 + (r.1.1.2.2.1.getD i default).2.1 then
          (r.1.1.2.2.1.getD i default).2.2 else 0) hl lpL_inner
  exact rat_sub' c1 (rat_sum' hm)
theorem lpL_rhs : ComputableInPolyTime (fun p : Inp × List ℚ =>
    -((List.range p.1.2.1.length).map (fun k =>
      ecost (p.1.2.1.getD k default) (p.2.getD k 0) * p.2.getD k 0)).sum) encIL Encoding.encRat := by
  have hl : ComputableInPolyTime (fun p : Inp × List ℚ => List.range p.1.2.1.length) encIL
      (encList encUnary) := by fun_prop
  have h1 : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ =>
      q.1.1.2.1.getD q.2 default) (encPair encIL encUnary) encEdge := by fun_prop
  have h2 : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ =>
      q.1.2.getD q.2 0) (encPair encIL encUnary) Encoding.encRat := by fun_prop
  have h3 : ComputableInPolyTime (fun q : (Inp × List ℚ) × ℕ =>
      ecost (q.1.1.2.1.getD q.2 default) (q.1.2.getD q.2 0) * q.1.2.getD q.2 0)
      (encPair encIL encUnary) Encoding.encRat := rat_mul' (ecost_pt' h1 h2) h2
  have hm := mapWithInput (f := fun (p : Inp × List ℚ) (k : ℕ) =>
      ecost (p.1.2.1.getD k default) (p.2.getD k 0) * p.2.getD k 0) hl h3
  exact rat_neg' (rat_sum' hm)
theorem lpL : ComputableInPolyTime (fun p : Inp × List ℚ =>
    ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
      (if j = 0 then p.1.2.2.2 else 0) -
      ((List.range p.1.2.2.1.length).map (fun i =>
        if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).2.1 then
          (p.1.2.2.1.getD i default).2.2 else 0)).sum),
     -((List.range p.1.2.1.length).map (fun k =>
      ecost (p.1.2.1.getD k default) (p.2.getD k 0) * p.2.getD k 0)).sum)) encIL encRow := by
  have hl : ComputableInPolyTime (fun p : Inp × List ℚ => List.range (1 + p.1.2.2.1.length * p.1.1))
      encIL (encList encUnary) := by fun_prop
  have hm := mapWithInput (f := fun (p : Inp × List ℚ) (j : ℕ) =>
      (if j = 0 then p.1.2.2.2 else 0) -
      ((List.range p.1.2.2.1.length).map (fun i =>
        if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).2.1 then
          (p.1.2.2.1.getD i default).2.2 else 0)).sum) hl lpL_coef
  exact hm.prod lpL_rhs
theorem lpRows_pt : ComputableInPolyTime (fun p : Inp × List ℚ => lpRows p.1 p.2)
    (encPair encInp (encList Encoding.encRat))
    (encList (encPair (encList Encoding.encRat) Encoding.encRat)) := by
  have h := listAppend' (listAppend' (listAppend' (cons' t_row0 (const [])) lpE) lpS)
    (cons' lpL (const []))
  have e : (fun p : Inp × List ℚ => lpRows p.1 p.2) = fun p =>
      (mkV (nVar p.1) (fun j => if j = 0 then -1 else 0), (0 : ℚ)) :: [] ++
      (List.range p.1.2.2.1.length).flatMap (fun i => (List.range p.1.2.1.length).map (fun k =>
        ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
          (if j = 1 + i * p.1.1 + (p.1.2.1.getD k default).2.1 then (1:ℚ) else 0) -
          (if j = 1 + i * p.1.1 + (p.1.2.1.getD k default).1 then 1 else 0) -
          (if j = 0 then (p.1.2.1.getD k default).2.2.2.2.2 else 0)),
         ecost (p.1.2.1.getD k default) (p.2.getD k 0)))) ++
      (List.range p.1.2.2.1.length).flatMap (fun i =>
        [((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
            if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).1 then (1:ℚ) else 0), (0:ℚ)),
         ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
            if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).1 then (-1:ℚ) else 0), (0:ℚ))]) ++
      ((List.range (1 + p.1.2.2.1.length * p.1.1)).map (fun j =>
        (if j = 0 then p.1.2.2.2 else 0) -
        ((List.range p.1.2.2.1.length).map (fun i =>
          if j = 1 + i * p.1.1 + (p.1.2.2.1.getD i default).2.1 then
            (p.1.2.2.1.getD i default).2.2 else 0)).sum),
       -((List.range p.1.2.1.length).map (fun k =>
        ecost (p.1.2.1.getD k default) (p.2.getD k 0) * p.2.getD k 0)).sum) :: [] := by
    funext p; rfl
  rw [e]; exact h
theorem lpObj_pt : ComputableInPolyTime lpObj encInp (encList Encoding.encRat) := by
  unfold lpObj mkV nVar Inp.C Inp.nV
  fun_prop
theorem core0_pt : ComputableInPolyTime core0 encInp Encoding.encRat := by
  have h1 : ComputableInPolyTime (fun I : Inp => lpRows I (loadsHat I)) encInp
      (encList (encPair (encList Encoding.encRat) Encoding.encRat)) :=
    lpRows_pt.comp (g := fun I => (I, loadsHat I)) (ComputableInPolyTime.id'.prod loadsHat_pt)
  have h2 := fopt_pt' h1 lpObj_pt
  unfold core0 lpLambda getV
  fun_prop
theorem core_pt : ComputableInPolyTime core encInpB Encoding.encRat := by
  unfold core
  exact core0_pt.comp compress_pt
end CPT2.MAINPT
end

open Turing.MultiTapeTM
theorem solution : ComputableInPolyTime CPT2.core CPT2.encInpB Encoding.encRat := CPT2.MAINPT.core_pt
