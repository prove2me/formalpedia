-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.phi_encode_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:24:41.582281+00:00
-- url     : https://prove2.me/submissions/244682a8-118c-4bd2-b440-243f0620e05f

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
set_option autoImplicit false

namespace QTE
open Turing.MultiTapeTM
open Encoding (encRat)
open LinearChoresCLS.Codec

abbrev encMatQ : List (List ℚ) ↪ List Bool := encList (encList encRat)

def gQ (rows : List (List ℚ)) (i j : ℕ) : ℚ := (rows.getD i []).getD j 0

def intQ (w : List Bool) : ℚ := if w.headD false then -((natVal w.tail : ℕ) : ℚ) else ((natVal w.tail : ℕ) : ℚ)

theorem intQ_poly : ComputableInPolyTime intQ encBits encRat := by
  unfold intQ
  have ha : ComputableInPolyTime (fun w : List Bool => natVal w.tail) encBits encNat :=
    .of_tidy (natVal_poly.comp ComputableTidilyInPolyTime.bitsTail)
  have hs : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    .of_tidy (ComputableTidilyInPolyTime.headD (encA := encBool) false)
  have hq := ComputableInPolyTime.rat_natCast' ha
  exact .of_tidy (ComputableTidilyInPolyTime.cond hs.tidy
    (ComputableInPolyTime.rat_neg' hq).tidy hq.tidy)

def intsOf : List Bool → List ℚ × List Bool := listOf intQ intRest
def irowsOf : List Bool → List (List ℚ) × List Bool :=
  listOf (fun u => (intsOf u).1) (fun u => (intsOf u).2)

theorem intsOf_poly : ComputableTidilyInPolyTime intsOf encBits (encPair (encList encRat) encBits) :=
  listOf_poly intQ intRest intQ_poly.tidy intRest_poly intRest_le
theorem intsOf_le (w : List Bool) : (intsOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ intRest_le _ _).trans (natRest_le _)
theorem irowsOf_poly : ComputableTidilyInPolyTime irowsOf encBits (encPair encMatQ encBits) :=
  listOf_poly _ _ (intsOf_poly.fst') (intsOf_poly.snd') intsOf_le

def mOf (x : List Bool) : ℕ := min x.length (natVal x)
def rowsOfQ (x : List Bool) : List (List ℚ) := (rowsOf (natRest x)).1
def csOf (x : List Bool) : List ℚ := (ratsOf (rowsOf (natRest x)).2).1
def betasOf (y : List Bool) : List ℚ := (intsOf (natRest y)).1
def WOf (y : List Bool) : List (List ℚ) := (irowsOf (intsOf (natRest y)).2).1

theorem mOf_poly : ComputableInPolyTime mOf encBits encUnary := by
  unfold mOf
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (.of_tidy natVal_poly)
theorem rowsOfQ_poly : ComputableInPolyTime rowsOfQ encBits encMatQ := by
  unfold rowsOfQ
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp (rowsOf_poly.comp natRest_poly))
theorem csOf_poly : ComputableInPolyTime csOf encBits (encList encRat) := by
  unfold csOf
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp (ratsOf_poly.comp
    ((ComputableTidilyInPolyTime.snd _ _).comp (rowsOf_poly.comp natRest_poly))))
theorem betasOf_poly : ComputableInPolyTime betasOf encBits (encList encRat) := by
  unfold betasOf
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp (intsOf_poly.comp natRest_poly))
theorem WOf_poly : ComputableInPolyTime WOf encBits encMatQ := by
  unfold WOf
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp (irowsOf_poly.comp
    ((ComputableTidilyInPolyTime.snd _ _).comp (intsOf_poly.comp natRest_poly))))

theorem mem_len {α : Type} (enc : α ↪ List Bool) (l : List α) (v : α) (hv : v ∈ l) :
    (enc v).length ≤ (encList enc l).length := by
  have h := length_encList_sublist enc (List.singleton_sublist.2 hv)
  simp only [encList_cons, encList_nil, List.append_nil, length_frame] at h
  omega

theorem listMax_poly (d : ℚ) : ComputableInPolyTime (fun l : List ℚ => l.foldr max d) (encList encRat) encRat := by
  refine ComputableInPolyTime.foldrWithInput_of_bounded_growth (list := fun l => l) (init := fun _ => d)
    (step := fun _ v s => max v s) (growth := fun l => (encList encRat l).length) (by fun_prop) (by fun_prop)
    (by fun_prop) PolyBounded.self ?_
  intro l s v hv
  rcases max_choice v s with h | h <;> rw [h]
  · have := mem_len encRat l v hv; omega
  · omega

@[fun_prop] theorem listMax_p {α : Type} {input : α ↪ List Bool} (d : ℚ) {l : α → List ℚ}
    (hl : ComputableInPolyTime l input (encList encRat)) :
    ComputableInPolyTime (fun a => (l a).foldr max d) input encRat :=
  (listMax_poly d).comp hl

def dSL (m : ℕ) (rows : List (List ℚ)) : ℚ := ((List.range m).map fun i => |gQ rows i i|).foldr max 1

def symWL (W : List (List ℚ)) (q r : ℕ) : ℚ := if q = r then 0 else if q < r then gQ W q r else gQ W r q

def rbL (n : ℕ) (W : List (List ℚ)) : ℚ :=
  1 + ((List.range n).map fun q => ((List.range n).map fun r => |symWL W q r|).sum).foldr max 0

def tauL (m : ℕ) (rb : ℚ) : ℚ := 1 / (4 * (m : ℚ) * rb)

theorem dSL_poly : ComputableInPolyTime (fun a : ℕ × List (List ℚ) => dSL a.1 a.2) (encPair encUnary encMatQ) encRat := by
  unfold dSL gQ; fun_prop
theorem rbL_poly : ComputableInPolyTime (fun a : ℕ × List (List ℚ) => rbL a.1 a.2) (encPair encUnary encMatQ) encRat := by
  unfold rbL symWL gQ; fun_prop
theorem tauL_poly : ComputableInPolyTime (fun a : ℕ × ℚ => tauL a.1 a.2) (encPair encUnary encRat) encRat := by
  unfold tauL
  have : ComputableInPolyTime (fun a : ℕ × ℚ => ((a.1 : ℕ) : ℚ)) (encPair encUnary encRat) encRat :=
    ComputableInPolyTime.rat_natCast' (.of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.fst _ _)))
  fun_prop

def shL (m : ℕ) (τ : ℚ) (o : ℕ) : ℚ := if o < m then -τ else if o < 2 * m then τ else 1 / 2

def ccL (m : ℕ) (rows : List (List ℚ)) (dS τ : ℚ) (o1 o2 : ℕ) : ℚ :=
  if (decide (o1 < m)) = (decide (o2 < m)) then
    (if (if o1 < m then o1 else o1 - m) = (if o2 < m then o2 else o2 - m) then 0
     else τ ^ 2 / 4 * (gQ rows (if o1 < m then o1 else o1 - m) (if o2 < m then o2 else o2 - m) / dS / 2 - 1))
  else
    (if (if o1 < m then o1 else o1 - m) = (if o2 < m then o2 else o2 - m) then
      τ ^ 2 / 4 * (gQ rows (if o1 < m then o1 else o1 - m) (if o1 < m then o1 else o1 - m) / dS)
     else τ ^ 2 / 4 * (gQ rows (if o1 < m then o1 else o1 - m) (if o2 < m then o2 else o2 - m) / dS / 2 + 1))

def pcB (m : ℕ) (rows W : List (List ℚ)) (dS τ : ℚ) (q1 q2 o1 o2 : ℕ) : ℚ :=
  if q1 ≠ q2 then symWL W q1 q2 * shL m τ o1 * shL m τ o2
  else if o1 < 2 * m ∧ o2 < 2 * m then ccL m rows dS τ o1 o2
  else if o1 < 2 * m ∨ o2 < 2 * m then (if min o1 o2 < m then τ / 8 else -τ / 8)
  else if o1 = o2 then 0 else -1 / 8

def pcL (m : ℕ) (rows W : List (List ℚ)) (dS τ : ℚ) (k l : ℕ) : ℚ :=
  pcB m rows W dS τ (k / (2 * m + 2)) (l / (2 * m + 2)) (k - k / (2 * m + 2) * (2 * m + 2)) (l - l / (2 * m + 2) * (2 * m + 2))

theorem ccL_poly : ComputableInPolyTime (fun a : (ℕ × List (List ℚ) × ℚ × ℚ) × ℕ × ℕ =>
    ccL a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2)
    (encPair (encPair encUnary (encPair encMatQ (encPair encRat encRat))) (encPair encUnary encUnary)) encRat := by
  unfold ccL gQ; fun_prop

@[fun_prop] theorem ccL_p {α : Type} {input : α ↪ List Bool} {m o1 o2 : α → ℕ} {rows : α → List (List ℚ)}
    {dS τ : α → ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hr : ComputableInPolyTime rows input encMatQ)
    (hd : ComputableInPolyTime dS input encRat) (ht : ComputableInPolyTime τ input encRat)
    (h1 : ComputableInPolyTime o1 input encUnary) (h2 : ComputableInPolyTime o2 input encUnary) :
    ComputableInPolyTime (fun a => ccL (m a) (rows a) (dS a) (τ a) (o1 a) (o2 a)) input encRat :=
  ccL_poly.comp (f := fun a : (ℕ × List (List ℚ) × ℚ × ℚ) × ℕ × ℕ =>
    ccL a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2) (g := fun a => ((m a, rows a, dS a, τ a), o1 a, o2 a))
    ((hm.prod (hr.prod (hd.prod ht))).prod (h1.prod h2))

attribute [local irreducible] ccL in
theorem pcB_poly : ComputableInPolyTime (fun a : (ℕ × List (List ℚ) × List (List ℚ) × ℚ × ℚ) × (ℕ × ℕ) × ℕ × ℕ =>
    pcB a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2)
    (encPair (encPair encUnary (encPair encMatQ (encPair encMatQ (encPair encRat encRat))))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) encRat := by
  unfold pcB symWL shL gQ; fun_prop

@[fun_prop] theorem pcB_p {α : Type} {input : α ↪ List Bool} {m q1 q2 o1 o2 : α → ℕ} {rows W : α → List (List ℚ)}
    {dS τ : α → ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hr : ComputableInPolyTime rows input encMatQ)
    (hW : ComputableInPolyTime W input encMatQ)
    (hd : ComputableInPolyTime dS input encRat) (ht : ComputableInPolyTime τ input encRat)
    (hq1 : ComputableInPolyTime q1 input encUnary) (hq2 : ComputableInPolyTime q2 input encUnary)
    (h1 : ComputableInPolyTime o1 input encUnary) (h2 : ComputableInPolyTime o2 input encUnary) :
    ComputableInPolyTime (fun a => pcB (m a) (rows a) (W a) (dS a) (τ a) (q1 a) (q2 a) (o1 a) (o2 a)) input encRat :=
  pcB_poly.comp (f := fun a : (ℕ × List (List ℚ) × List (List ℚ) × ℚ × ℚ) × (ℕ × ℕ) × ℕ × ℕ =>
    pcB a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2)
    (g := fun a => ((m a, rows a, W a, dS a, τ a), (q1 a, q2 a), o1 a, o2 a))
    ((hm.prod (hr.prod (hW.prod (hd.prod ht)))).prod ((hq1.prod hq2).prod (h1.prod h2)))

attribute [local irreducible] pcB in

theorem pcL_poly : ComputableInPolyTime (fun a : (ℕ × List (List ℚ) × List (List ℚ) × ℚ × ℚ) × ℕ × ℕ =>
    pcL a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2.1 a.2.2)
    (encPair (encPair encUnary (encPair encMatQ (encPair encMatQ (encPair encRat encRat)))) (encPair encUnary encUnary)) encRat := by
  unfold pcL; fun_prop

@[fun_prop] theorem pcL_p {α : Type} {input : α ↪ List Bool} {m k l : α → ℕ} {rows W : α → List (List ℚ)}
    {dS τ : α → ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hr : ComputableInPolyTime rows input encMatQ)
    (hW : ComputableInPolyTime W input encMatQ)
    (hd : ComputableInPolyTime dS input encRat) (ht : ComputableInPolyTime τ input encRat)
    (hk : ComputableInPolyTime k input encUnary) (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun a => pcL (m a) (rows a) (W a) (dS a) (τ a) (k a) (l a)) input encRat :=
  pcL_poly.comp (f := fun a : (ℕ × List (List ℚ) × List (List ℚ) × ℚ × ℚ) × ℕ × ℕ =>
    pcL a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2.1 a.2.2)
    (g := fun a => ((m a, rows a, W a, dS a, τ a), k a, l a))
    ((hm.prod (hr.prod (hW.prod (hd.prod ht)))).prod (hk.prod hl))

def linB (m : ℕ) (dS τ : ℚ) (cs betas : List ℚ) (q o : ℕ) : ℚ :=
  if o < m then τ ^ 2 / 4 * (cs.getD o 0 / dS) - τ * betas.getD q 0
  else if o < 2 * m then τ ^ 2 / 4 * (cs.getD (o - m) 0 / dS) + τ * betas.getD q 0
  else betas.getD q 0 / 2

def linL (m : ℕ) (dS τ : ℚ) (cs betas : List ℚ) (k : ℕ) : ℚ :=
  linB m dS τ cs betas (k / (2 * m + 2)) (k - k / (2 * m + 2) * (2 * m + 2))

theorem linL_poly : ComputableInPolyTime (fun a : (ℕ × ℚ × ℚ × List ℚ × List ℚ) × ℕ =>
    linL a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2)
    (encPair (encPair encUnary (encPair encRat (encPair encRat (encPair (encList encRat) (encList encRat))))) encUnary)
    encRat := by
  unfold linL linB; fun_prop

@[fun_prop] theorem linL_p {α : Type} {input : α ↪ List Bool} {m k : α → ℕ} {cs betas : α → List ℚ}
    {dS τ : α → ℚ}
    (hm : ComputableInPolyTime m input encUnary) 
    (hd : ComputableInPolyTime dS input encRat) (ht : ComputableInPolyTime τ input encRat)
    (hc : ComputableInPolyTime cs input (encList encRat)) (hb : ComputableInPolyTime betas input (encList encRat))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => linL (m a) (dS a) (τ a) (cs a) (betas a) (k a)) input encRat :=
  linL_poly.comp (f := fun a : (ℕ × ℚ × ℚ × List ℚ × List ℚ) × ℕ =>
    linL a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2)
    (g := fun a => ((m a, dS a, τ a, cs a, betas a), k a))
    ((hm.prod (hd.prod (ht.prod (hc.prod hb)))).prod hk)

@[fun_prop] theorem dSL_p {α : Type} {input : α ↪ List Bool} {m : α → ℕ} {rows : α → List (List ℚ)}
    (hm : ComputableInPolyTime m input encUnary) (hr : ComputableInPolyTime rows input encMatQ) :
    ComputableInPolyTime (fun a => dSL (m a) (rows a)) input encRat :=
  dSL_poly.comp (f := fun a : ℕ × List (List ℚ) => dSL a.1 a.2) (g := fun a => (m a, rows a)) (hm.prod hr)
@[fun_prop] theorem rbL_p {α : Type} {input : α ↪ List Bool} {m : α → ℕ} {rows : α → List (List ℚ)}
    (hm : ComputableInPolyTime m input encUnary) (hr : ComputableInPolyTime rows input encMatQ) :
    ComputableInPolyTime (fun a => rbL (m a) (rows a)) input encRat :=
  rbL_poly.comp (f := fun a : ℕ × List (List ℚ) => rbL a.1 a.2) (g := fun a => (m a, rows a)) (hm.prod hr)
@[fun_prop] theorem tauL_p {α : Type} {input : α ↪ List Bool} {m : α → ℕ} {r : α → ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hr : ComputableInPolyTime r input encRat) :
    ComputableInPolyTime (fun a => tauL (m a) (r a)) input encRat :=
  tauL_poly.comp (f := fun a : ℕ × ℚ => tauL a.1 a.2) (g := fun a => (m a, r a)) (hm.prod hr)

def entryL (m : ℕ) (rows W : List (List ℚ)) (dS τ : ℚ) (k l : ℕ) : ℚ :=
  if k = l then 0 else (pcL m rows W dS τ k l + pcL m rows W dS τ l k) / 2

@[fun_prop] theorem lnNatU_p {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encNat (f a)) input encBits :=
  .of_tidy (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp hf.tidy))
@[fun_prop] theorem lnRatList_p {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encList
      NetworkEquilibriumCLS.LinearNash.encRat (f a)) input encBits :=
  .of_tidy (lnRatList_poly.comp hf.tidy)
@[fun_prop] theorem lnRatRows_p {α : Type} {input : α ↪ List Bool} {f : α → List (List ℚ)}
    (hf : ComputableInPolyTime f input encMatQ) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encList
      (NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat) (f a)) input encBits :=
  .of_tidy (lnRatRows_poly.comp hf.tidy)

abbrev encA : ℕ × List (List ℚ) × List ℚ × ℕ × List ℚ × List (List ℚ) ↪ List Bool :=
  encPair encUnary (encPair encMatQ (encPair (encList encRat) (encPair encUnary (encPair (encList encRat) encMatQ))))

abbrev ArgT := ℕ × List (List ℚ) × List ℚ × ℕ × List ℚ × List (List ℚ)

def NL (a : ArgT) : ℕ := a.2.2.2.1 * (2 * a.1 + 2)
def dSA (a : ArgT) : ℚ := dSL a.1 a.2.1
def tauA (a : ArgT) : ℚ := tauL a.1 (rbL a.2.2.2.1 a.2.2.2.2.2)

theorem NL_poly : ComputableInPolyTime NL encA encUnary := by unfold NL; fun_prop
theorem dSA_poly : ComputableInPolyTime dSA encA encRat := by unfold dSA; fun_prop
theorem tauA_poly : ComputableInPolyTime tauA encA encRat := by unfold tauA; fun_prop

def rowL (b : ArgT × ℕ) : List ℚ :=
  (List.range (NL b.1)).map fun l => entryL b.1.1 b.1.2.1 b.1.2.2.2.2.2 (dSA b.1) (tauA b.1) b.2 l

attribute [local irreducible] pcL NL dSA tauA in
theorem rowL_poly : ComputableInPolyTime rowL (encPair encA encUnary) (encList encRat) := by
  have := NL_poly; have := dSA_poly; have := tauA_poly
  unfold rowL entryL; fun_prop

def matL (a : ArgT) : List (List ℚ) := (List.range (NL a)).map fun k => rowL (a, k)

attribute [local irreducible] rowL NL in
theorem matL_poly : ComputableInPolyTime matL encA encMatQ := by
  have := NL_poly; have := rowL_poly
  unfold matL; fun_prop

def linsL (a : ArgT) : List ℚ := (List.range (NL a)).map fun k => linL a.1 (dSA a) (tauA a) a.2.2.1 a.2.2.2.2.1 k

attribute [local irreducible] linL NL dSA tauA in
theorem linsL_poly : ComputableInPolyTime linsL encA (encList encRat) := by
  have := NL_poly; have := dSA_poly; have := tauA_poly
  unfold linsL; fun_prop

def outE (a : ArgT) : List Bool :=
  NetworkEquilibriumCLS.LinearNash.encNat (NL a) ++
  NetworkEquilibriumCLS.LinearNash.encList
    (NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat) (matL a) ++
  NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat (linsL a)

attribute [local irreducible] NL matL linsL in
theorem outE_poly : ComputableInPolyTime outE encA encBits := by
  have h1 : ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encNat (NL a)) encA encBits :=
    lnNatU_p NL_poly
  have h2 := lnRatRows_p matL_poly
  have h3 := lnRatList_p linsL_poly
  unfold outE
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend h1 h2) h3

def nOf (y : List Bool) : ℕ := min y.length (natVal y)
theorem nOf_poly : ComputableInPolyTime nOf encBits encUnary := by
  unfold nOf
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (.of_tidy natVal_poly)

def Gf (p : List Bool × List Bool) : List Bool :=
  outE (mOf p.1, rowsOfQ p.1, csOf p.1, nOf p.2, betasOf p.2, WOf p.2)

theorem Gf_poly : ComputableInPolyTime Gf (encPair encBits encBits) encBits := by
  have hA : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (mOf p.1, rowsOfQ p.1, csOf p.1, nOf p.2, betasOf p.2, WOf p.2)) (encPair encBits encBits) encA :=
    (mOf_poly.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod ((rowsOfQ_poly.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod
      ((csOf_poly.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod ((nOf_poly.comp (ComputableInPolyTime.snd' ComputableInPolyTime.id')).prod
        ((betasOf_poly.comp (ComputableInPolyTime.snd' ComputableInPolyTime.id')).prod (WOf_poly.comp (ComputableInPolyTime.snd' ComputableInPolyTime.id'))))))
  exact outE_poly.comp hA

end QTE

namespace QTE
open NetworkEquilibriumCLS.LinearNash

def rowsP {m : ℕ} (p : Quadratic m) : List (List ℚ) := List.ofFn fun i => List.ofFn (p.Q i)
def Wl {n : ℕ} (h : BooleanPolynomial n) : List (List ℚ) := List.ofFn fun q => List.ofFn fun r => ((h.weight q r : ℤ) : ℚ)

theorem gQ_rowsP {m : ℕ} (p : Quadratic m) (i j : Fin m) : gQ (rowsP p) i j = p.Q i j := by
  simp [gQ, rowsP]
theorem gQ_rowsP' {m : ℕ} (p : Quadratic m) (i j : ℕ) (hi : i < m) (hj : j < m) :
    gQ (rowsP p) i j = p.Q ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [gQ, rowsP, hi, hj]
theorem gQ_Wl {n : ℕ} (h : BooleanPolynomial n) (i j : Fin n) : gQ (Wl h) i j = h.weight i j := by
  simp [gQ, Wl]

theorem symWL_spec {n : ℕ} (h : BooleanPolynomial n) (q r : Fin n) :
    symWL (Wl h) q r = (symmetricWeight h q r : ℚ) := by
  unfold symWL symmetricWeight
  by_cases hqr : q = r
  · subst hqr; simp
  · have hv : q.val ≠ r.val := fun e => hqr (Fin.ext e)
    rw [if_neg hv, if_neg hqr]
    by_cases hlt : q < r
    · rw [if_pos (show q.val < r.val from hlt), if_pos hlt, gQ_Wl]
    · rw [if_neg (show ¬ q.val < r.val from hlt), if_neg hlt, gQ_Wl]

theorem shL_spec {n : ℕ} (m : ℕ) (h : BooleanPolynomial n) (o : ℕ) :
    shL m (tauQ m h) o = shiftCoeff m h (kindOf m o) := by
  unfold shL kindOf
  split_ifs <;> simp [shiftCoeff]

theorem pcB_spec {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) (q1 q2 : Fin n) (o1 o2 : ℕ)
    (ho1 : o1 < 2 * m + 2) (ho2 : o2 < 2 * m + 2) :
    pcB m (rowsP p) (Wl h) (diagScale p) (tauQ m h) q1 q2 o1 o2 =
      pairCoeff p h (q1, kindOf m o1) (q2, kindOf m o2) := by
  unfold pcB pairCoeff
  by_cases hq : q1 = q2
  · subst hq
    simp only [ne_eq, not_true_eq_false, if_false]
    unfold kindOf ccL
    split_ifs <;> (try (exfalso; omega)) <;> (try simp (disch := omega) only [gQ_rowsP']) <;> simp_all [normalizeQ] <;> (exfalso; omega)
  · have hv : q1.val ≠ q2.val := fun e => hq (Fin.ext e)
    simp only [ne_eq, hv, not_false_eq_true, if_true, hq]
    rw [symWL_spec, shL_spec, shL_spec]

theorem mod_eq (k K : ℕ) : k - k / K * K = k % K := by
  have := Nat.div_add_mod k K
  rw [Nat.mul_comm] at this
  omega

theorem pcL_spec {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) (k l : Fin (n * (2 * m + 2))) :
    pcL m (rowsP p) (Wl h) (diagScale p) (tauQ m h) k l = pairCoeff p h (coordOf k) (coordOf l) := by
  unfold pcL coordOf
  rw [mod_eq, mod_eq]
  exact pcB_spec p h ⟨k.val / (2 * m + 2), (coordOf k).1.isLt⟩ ⟨l.val / (2 * m + 2), (coordOf l).1.isLt⟩
    _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

def cL {m : ℕ} (p : Quadratic m) : List ℚ := List.ofFn p.c
def betaL {n : ℕ} (h : BooleanPolynomial n) : List ℚ := List.ofFn fun q => ((h.beta q : ℤ) : ℚ)

theorem linB_spec {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) (q : Fin n) (o : ℕ)
    (ho : o < 2 * m + 2) :
    linB m (diagScale p) (tauQ m h) (cL p) (betaL h) q o = linCoeff p h (q, kindOf m o) := by
  unfold linB linCoeff kindOf
  split_ifs with h1 h2 h3
  · simp [cL, betaL, normalizeQ, h1]
  · have h4 : o - m < m := by omega
    simp [cL, betaL, normalizeQ, h4]
  · simp [betaL]
  · simp [betaL]

theorem linL_spec {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) (k : Fin (n * (2 * m + 2))) :
    linL m (diagScale p) (tauQ m h) (cL p) (betaL h) k = linCoeff p h (coordOf k) := by
  unfold linL coordOf
  rw [mod_eq]
  exact linB_spec p h ⟨k.val / (2 * m + 2), (coordOf k).1.isLt⟩ _ (Nat.mod_lt _ (by omega))

theorem ofFn_range {α : Type} {N : ℕ} (f : Fin N → α) (g : ℕ → α) (hfg : ∀ k : Fin N, f k = g k) :
    List.ofFn f = (List.range N).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact hfg ⟨i, by simpa using h1⟩

theorem dSL_spec {m : ℕ} (p : Quadratic m) : dSL m (rowsP p) = diagScale p := by
  unfold dSL diagScale
  rw [ofFn_range (fun i => |p.Q i i|) (fun i => |gQ (rowsP p) i i|) (fun k => by rw [gQ_rowsP])]

theorem foldr_max_le (l : List ℚ) (d b : ℚ) (hd : d ≤ b) (hl : ∀ x ∈ l, x ≤ b) : l.foldr max d ≤ b := by
  induction l with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))

theorem le_foldr_max (l : List ℚ) (d x : ℚ) (hx : x ∈ l) : x ≤ l.foldr max d := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem d_le_foldr_max (l : List ℚ) (d : ℚ) : d ≤ l.foldr max d := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact ih.trans (le_max_right _ _)

theorem foldr_sup {n : ℕ} (g : Fin n → ℕ) :
    (List.ofFn fun q => ((g q : ℕ) : ℚ)).foldr max 0 = ((Finset.univ.sup g : ℕ) : ℚ) := by
  apply le_antisymm
  · apply foldr_max_le _ _ _ (by positivity)
    intro x hx
    obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hx
    exact_mod_cast Finset.le_sup (f := g) (Finset.mem_univ q)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
      rw [hq]
      exact le_foldr_max _ _ _ (List.mem_ofFn.2 ⟨q, rfl⟩)

theorem rbL_spec {n : ℕ} (h : BooleanPolynomial n) : rbL n (Wl h) = (rowBound h : ℚ) := by
  unfold rbL rowBound
  have hin : ∀ q : Fin n, ((List.range n).map fun r => |symWL (Wl h) q r|).sum =
      (((∑ r, (symmetricWeight h q r).natAbs : ℕ)) : ℚ) := by
    intro q
    rw [← ofFn_range (fun r : Fin n => |symWL (Wl h) q r|) _ (fun _ => rfl), List.sum_ofFn]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [symWL_spec, Nat.cast_natAbs, Int.cast_abs]
  rw [← ofFn_range (fun q : Fin n => (((∑ r, (symmetricWeight h q r).natAbs : ℕ)) : ℚ)) _ (fun q => (hin q).symm),
    foldr_sup]
  push_cast; ring

theorem tau_spec {m n : ℕ} (h : BooleanPolynomial n) : tauL m (rbL n (Wl h)) = tauQ m h := by
  rw [rbL_spec]; rfl

theorem outE_spec {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) :
    outE (m, rowsP p, cL p, n, betaL h, Wl h) = encQuadratic (phiQuadratic p h) := by
  have hdS : dSA (m, rowsP p, cL p, n, betaL h, Wl h) = diagScale p := dSL_spec p
  have hτ : tauA (m, rowsP p, cL p, n, betaL h, Wl h) = tauQ m h := tau_spec h
  have hN : NL (m, rowsP p, cL p, n, betaL h, Wl h) = n * (2 * m + 2) := rfl
  have hmat : matL (m, rowsP p, cL p, n, betaL h, Wl h) =
      List.ofFn fun i => List.ofFn ((phiQuadratic p h).Q i) := by
    unfold matL
    rw [hN]
    symm
    apply ofFn_range
    intro k
    unfold rowL
    rw [hN, hdS, hτ]
    apply ofFn_range
    intro l
    simp only [phiQuadratic, entryL]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hv : k.val ≠ l.val := fun e => hkl (Fin.ext e)
      rw [if_neg hkl, if_neg hv, pcL_spec, pcL_spec]
  have hlin : linsL (m, rowsP p, cL p, n, betaL h, Wl h) = List.ofFn (phiQuadratic p h).c := by
    unfold linsL
    rw [hN, hdS, hτ]
    symm
    apply ofFn_range
    intro k
    rw [linL_spec]; rfl
  unfold outE encQuadratic encVector
  rw [hN, hmat, hlin]

open LinearChoresCLS.Codec in
theorem parseN_spec' {α β : Type} (val : List Bool → β) (rest : List Bool → List Bool) (enc : α → List Bool)
    (f : α → β) (hval : ∀ a r, val (enc a ++ r) = f a) (hrest : ∀ a r, rest (enc a ++ r) = r)
    (xs : List α) (acc : List β) (r : List Bool) :
    (pstep val rest)^[xs.length] (acc, xs.flatMap enc ++ r) = (acc ++ xs.map f, r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.append_assoc, pstep, hval, hrest]
    rw [ih]; simp

open LinearChoresCLS.Codec in
theorem listOf_spec' {α β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : α → List Bool) (f : α → β) (hne : ∀ b, enc b ≠ [])
    (hval : ∀ b r, val (enc b ++ r) = f b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List α) (r : List Bool) :
    listOf val rest (encList enc xs ++ r) = (xs.map f, r) := by
  unfold listOf
  simp only [encList, List.append_assoc, natRest_spec, natVal_spec]
  have hlen : xs.length ≤ (xs.flatMap enc ++ r).length := by
    simp only [List.length_append, List.length_flatMap]
    have : ∀ l : List α, l.length ≤ (l.map fun b => (enc b).length).sum := by
      intro l; induction l with
      | nil => simp
      | cons b l ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := List.length_pos_of_ne_nil (hne b); omega
    have := this xs; omega
  rw [min_eq_right hlen]
  unfold parseN
  rw [parseN_spec' val rest enc f hval hrest xs [] r]; simp

open LinearChoresCLS.Codec in
theorem intQ_spec (z : ℤ) (r : List Bool) : intQ (encInt z ++ r) = (z : ℚ) := by
  unfold intQ encInt
  simp only [List.cons_append, List.headD_cons, List.tail_cons, natVal_spec]
  by_cases hz : z < 0
  · simp only [hz, decide_true, if_true]
    have : ((z.natAbs : ℕ) : ℚ) = -(z : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hz)]
    rw [this, neg_neg]
  · simp only [hz, decide_false, Bool.false_eq_true, if_false]
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast (not_lt.1 hz))]

open LinearChoresCLS.Codec in
theorem intRest_spec' (z : ℤ) (r : List Bool) : intRest (encInt z ++ r) = r := by
  unfold intRest encInt
  simp only [List.cons_append, List.tail_cons, natRest_spec]

theorem encInt_ne (z : ℤ) : encInt z ≠ [] := by simp [encInt]

theorem intsOf_spec (zs : List ℤ) (r : List Bool) :
    intsOf (encList encInt zs ++ r) = (zs.map (Int.cast : ℤ → ℚ), r) :=
  listOf_spec' intQ LinearChoresCLS.Codec.intRest encInt _ encInt_ne intQ_spec intRest_spec' zs r

theorem encListInt_ne (zs : List ℤ) : encList encInt zs ≠ [] := by simp [encList, encNat]

theorem irowsOf_spec (R : List (List ℤ)) (r : List Bool) :
    irowsOf (encList (encList encInt) R ++ r) = (R.map (fun row => row.map (Int.cast : ℤ → ℚ)), r) :=
  listOf_spec' _ _ (encList encInt) _ encListInt_ne (fun b r => by simp [intsOf_spec])
    (fun b r => by simp [intsOf_spec]) R r

theorem n_le_lenB {n : ℕ} (h : BooleanPolynomial n) : n ≤ (encBoolean h).length := by
  have hrow : ∀ (l : List (List ℤ)), l.length ≤ (l.flatMap fun r => encList encInt r).length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ (encList encInt a).length := by
        simp [encList, encNat]; omega
      omega
  have h1 := hrow (List.ofFn fun i => List.ofFn (h.weight i))
  rw [List.length_ofFn] at h1
  have e : (encList (encList encInt) (List.ofFn fun i => List.ofFn (h.weight i))).length =
      (encNat (List.ofFn fun i => List.ofFn (h.weight i)).length).length +
      ((List.ofFn fun i => List.ofFn (h.weight i)).flatMap fun r => encList encInt r).length := by
    rw [encList, List.length_append]
  unfold encBoolean
  rw [List.length_append, List.length_append, e]
  omega

open LinearChoresCLS.Codec in
theorem parseB {n : ℕ} (h : BooleanPolynomial n) :
    nOf (encBoolean h) = n ∧ betasOf (encBoolean h) = betaL h ∧ WOf (encBoolean h) = Wl h := by
  have hv : natVal (encBoolean h) = n := by
    unfold encBoolean; rw [List.append_assoc]; exact natVal_spec _ _
  have hr : natRest (encBoolean h) = encList encInt (List.ofFn h.beta) ++
      (encList (encList encInt) (List.ofFn fun i => List.ofFn (h.weight i)) ++ []) := by
    unfold encBoolean; rw [List.append_assoc, natRest_spec, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · unfold nOf; rw [hv]; exact min_eq_right (n_le_lenB h)
  · unfold betasOf betaL; rw [hr, intsOf_spec, List.map_ofFn]; rfl
  · unfold WOf Wl; rw [hr, intsOf_spec, irowsOf_spec, List.map_ofFn]
    show List.ofFn _ = _
    congr 1; funext q; simp [List.map_ofFn]; rfl

theorem n_le_len {n : ℕ} (p : Quadratic n) : n ≤ (encQuadratic p).length := by
  have hrow : ∀ (l : List (List ℚ)), l.length ≤ (l.flatMap fun r => encList encRat r).length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ (encList encRat a).length := by
        simp [encList, encNat]; omega
      omega
  have h := hrow (List.ofFn fun i => List.ofFn (p.Q i))
  rw [List.length_ofFn] at h
  have e : (encList (encList encRat) (List.ofFn fun i => List.ofFn (p.Q i))).length =
      (encNat (List.ofFn fun i => List.ofFn (p.Q i)).length).length +
      ((List.ofFn fun i => List.ofFn (p.Q i)).flatMap fun r => encList encRat r).length := by
    rw [encList, List.length_append]
  unfold encQuadratic
  rw [List.length_append, List.length_append, e]
  omega

open LinearChoresCLS.Codec in
theorem parseQ {m : ℕ} (p : Quadratic m) :
    mOf (encQuadratic p) = m ∧ rowsOfQ (encQuadratic p) = rowsP p ∧ csOf (encQuadratic p) = cL p := by
  have h1 := natVal_spec m ((encList (encList encRat) (List.ofFn fun i => List.ofFn (p.Q i))) ++ encVector p.c)
  have h2 := natRest_spec m ((encList (encList encRat) (List.ofFn fun i => List.ofFn (p.Q i))) ++ encVector p.c)
  have h3 := rowsOf_spec (List.ofFn fun i => List.ofFn (p.Q i)) (encVector p.c)
  have h4 := ratsOf_spec (List.ofFn p.c) []
  rw [List.append_nil] at h4
  have hv : natVal (encQuadratic p) = m := by unfold encQuadratic; rw [List.append_assoc]; exact h1
  refine ⟨?_, ?_, ?_⟩
  · unfold mOf; rw [hv]; exact min_eq_right (n_le_len p)
  · unfold rowsOfQ encQuadratic; rw [List.append_assoc, h2, h3]; rfl
  · unfold csOf encQuadratic; rw [List.append_assoc, h2, h3]; unfold encVector; exact congrArg Prod.fst h4

theorem Gf_spec {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) :
    Gf (encQuadratic p, encBoolean h) = encQuadratic (phiQuadratic p h) := by
  obtain ⟨a1, a2, a3⟩ := parseQ p
  obtain ⟨b1, b2, b3⟩ := parseB h
  unfold Gf
  simp only [a1, a2, a3, b1, b2, b3]
  exact outE_spec p h

end QTE

namespace QTE
open CookPvsNP

theorem reverse_poly (A : Type) [Fintype A] [DecidableEq A] :
    PolyTimeComputable (List.reverse : List A → List A) := by
  obtain ⟨k,hk⟩ := polynomial_absorb 3 1 1
  apply stack_program_polytime (transferProg false (fun b : Bool => b)) false true _ k
  intro w
  let s : Bool → List A := fun b => if b = false then w else []
  refine ⟨_,_, ?_, stack_transfer false (fun b : Bool => b) s, ?_⟩
  · simpa [s] using (show 3*w.length+1 ≤ w.length^k+k by specialize hk w.length; simp at hk; omega)
  · simp [transferStore,s]

theorem id_poly : PolyTimeComputable (fun x : List Bool => x) := by
  have h := polyTimeComputable_comp _ _ (reverse_poly Bool) (reverse_poly Bool)
  have he : (List.reverse ∘ List.reverse : List Bool → List Bool) = fun x => x := by
    funext x; simp
  rwa [he] at h

end QTE

open NetworkEquilibriumCLS.LinearNash QTE in
theorem solution : ∀ fB : List Bool → List Bool, PolyTime fB →
    ∃ F : List Bool → List Bool, PolyTime F ∧
      ∀ (m : ℕ) (p : Quadratic m) (n : ℕ) (h : BooleanPolynomial n),
        fB (encQuadratic p) = encBoolean h → F (encQuadratic p) = encQuadratic (phiQuadratic p h) := by
  intro fB hfB
  have hid : CookPvsNP.PolyTimeComputable (fun x : List Bool => x) := id_poly
  obtain ⟨dG, hdG, sG⟩ := NadlerCLS.decoder_of_clib Gf Gf_poly
  have hT := CookPvsNP.polyTimeComputable_tagged_pair (fun x : List Bool => x) fB hid hfB
  have hF := CookPvsNP.polyTimeComputable_comp _ dG hT hdG
  refine ⟨_, hF, fun m p n h hB => ?_⟩
  simp only [Function.comp_apply]
  rw [sG, hB, Gf_spec]
