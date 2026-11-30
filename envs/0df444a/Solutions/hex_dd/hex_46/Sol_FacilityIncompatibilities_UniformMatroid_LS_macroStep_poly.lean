-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.macroStep_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:47:56.739671+00:00
-- url     : https://prove2.me/submissions/8653b2f9-c11e-4ed1-8796-f7766a4ad1c8

import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_3b.hex_f6.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_TidyNormalForm
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_e3.hex_c1.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Bounds
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_ec.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeBinaryDivision
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.PM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev PT {α β : Type} (f : α → β) (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) : Prop :=
  ComputableTidilyInPolyTime f e1 e2
variable {γ : Type} {E : γ ↪ List Bool}
theorem bnat_unary {f : γ → ℕ} (h : PT f E encUnary) : PT f E encNat := unary_to_binary.comp' h
theorem badd {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => l x + r x) E encNat := binary_add' hl hr
theorem bmul {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => l x * r x) E encNat := binary_mul' hl hr
theorem bsub {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => l x - r x) E encNat := binary_sub' hl hr
theorem bdiv {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => l x / r x) E encNat :=
  (ComputableInPolyTime.binary_div.tidy).comp' (hl.prod hr)
theorem bmin {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => min (l x) (r x)) E encNat := by
  have h : (fun x => min (l x) (r x)) = fun x => if l x ≤ r x then l x else r x := by
    funext x; simp only [min_def]
  rw [h]; exact ite_decide (binary_le' hl hr) hl hr
theorem bconst (c : ℕ) : PT (fun _ : γ => c) E encNat := const c
theorem blt {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => decide (l x < r x)) E encBool := binary_lt' hl hr
theorem ble {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => decide (l x ≤ r x)) E encBool := binary_le' hl hr
theorem beqn {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => decide (l x = r x)) E encBool := decide_eq' hl hr
theorem bnen {l r : γ → ℕ} (hl : PT l E encNat) (hr : PT r E encNat) :
    PT (fun x => decide (l x ≠ r x)) E encBool := decide_ne hl hr
theorem band {l r : γ → Bool} (hl : PT l E encBool) (hr : PT r E encBool) :
    PT (fun x => l x && r x) E encBool := bool_and' hl hr
theorem bor {l r : γ → Bool} (hl : PT l E encBool) (hr : PT r E encBool) :
    PT (fun x => l x || r x) E encBool := bool_or.comp' (hl.prod hr)
theorem bnot {l : γ → Bool} (hl : PT l E encBool) : PT (fun x => !l x) E encBool :=
  bool_not.comp' hl
theorem getDNat {l : γ → List ℕ} {i : γ → ℕ} (hl : PT l E (encList encNat))
    (hi : PT i E encNat) : PT (fun x => (l x).getD (i x) 0) E encNat :=
  listGetD_binary 0 hl hi
theorem getDBool {l : γ → List Bool} {i : γ → ℕ} (hl : PT l E (encList encBool))
    (hi : PT i E encNat) : PT (fun x => (l x).getD (i x) false) E encBool :=
  listGetD_binary false hl hi
theorem pr_n {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).n) E encUnary :=
  (fst _ _).comp' h
theorem pr_m {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).m) E encUnary :=
  (fst _ _).comp' ((snd _ _).comp' h)
theorem pr_dist {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).dist) E (encList encNat) :=
  (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' h))
theorem pr_F0 {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).F0) E encNat :=
  (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' h)))
theorem pr_K {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).K) E encNat :=
  (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' h))))
theorem pr_Niter {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).Niter) E encNat :=
  (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp'
    ((snd _ _).comp' h)))))
theorem pr_nB {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).n) E encNat :=
  bnat_unary (pr_n h)
theorem pr_mB {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => (pr x).m) E encNat :=
  bnat_unary (pr_m h)
theorem big_pt {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => big (pr x)) E encNat := by
  unfold big
  exact badd (binary_sum.comp' (pr_dist h)) (bconst 1)
theorem dget_pt {pr : γ → Par} {j i : γ → ℕ} (h : PT pr E parEnc) (hj : PT j E encNat)
    (hi : PT i E encNat) : PT (fun x => dget (pr x) (j x) (i x)) E encNat := by
  unfold dget
  exact ite_decide (blt hi (pr_mB h))
    (getDNat (pr_dist h) (badd (bmul hj (pr_mB h)) hi)) (big_pt h)
theorem sat_pt {m : γ → ℕ} {sig : γ → List ℕ} {j : γ → ℕ} (hm : PT m E encNat)
    (hs : PT sig E (encList encNat)) (hj : PT j E encNat) :
    PT (fun x => sat (m x) (sig x) (j x)) E encNat := by
  have : (fun x => sat (m x) (sig x) (j x)) =
      fun x => if j x < (sig x).length then (sig x).getD (j x) 0 else m x + 1 := by
    funext x; unfold sat
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (sig x).length ≤ j x)]
  rw [this]
  exact ite_decide (blt hj (bnat_unary ((length_list encNat).comp' hs))) (getDNat hs hj)
    (badd hm (bconst 1))
theorem exch_pt {pr : γ → Par} {u : γ → ℕ} {sig : γ → List ℕ} {ans : γ → List Bool}
    {a b : γ → ℕ} (h : PT pr E parEnc) (hu : PT u E encNat) (hs : PT sig E (encList encNat))
    (hans : PT ans E (encList encBool)) (ha : PT a E encNat) (hb : PT b E encNat) :
    PT (fun x => exch (pr x) (u x) (sig x) (ans x) (a x) (b x)) E encBool := by
  unfold exch
  have hsa := sat_pt (pr_mB h) hs ha
  have hsb := sat_pt (pr_mB h) hs hb
  exact band (band (band (band (ble ha hu) (blt hb hu)) (bnen ha hb)) (bnen hsa hsb))
    (ite_decide (blt hsb (pr_mB h)) (getDBool hans (badd (bmul ha (pr_nB h)) hb))
      (beqn hsb (pr_mB h)))
theorem free_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig : γ → List ℕ}
    {ans : γ → List Bool} {a i : γ → ℕ} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool)) (hs : PT sig E (encList encNat))
    (hans : PT ans E (encList encBool)) (ha : PT a E encNat) (hi : PT i E encNat) :
    PT (fun x => free (pr x) (u x) (X x) (sig x) (ans x) (a x) (i x)) E encBool := by
  unfold free
  have hsa := sat_pt (pr_mB h) hs ha
  exact band (band (ble ha hu) (bnen hsa hi))
    (ite_decide (blt hi (pr_mB h))
      (band (getDBool hX hi) (getDBool hans
        (badd (badd (bmul (pr_nB h) (pr_nB h)) (bmul ha (pr_mB h))) hi)))
      (beqn hi (pr_mB h)))
theorem K2_pt {pr : γ → Par} (h : PT pr E parEnc) : PT (fun x => K2 (pr x)) E encNat := by
  unfold K2; exact badd (pr_nB h) (bconst 3)
theorem rcEx_pt {pr : γ → Par} {sig p : γ → List ℕ} {a b : γ → ℕ} (h : PT pr E parEnc)
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat)) (ha : PT a E encNat)
    (hb : PT b E encNat) : PT (fun x => rcEx (pr x) (sig x) (p x) (a x) (b x)) E encNat := by
  unfold rcEx
  have hsb := sat_pt (pr_mB h) hs hb
  exact bsub (badd (getDNat hp hb) (dget_pt h ha hsb)) (badd (getDNat hp ha) (dget_pt h hb hsb))
theorem rcFr_pt {pr : γ → Par} {p : γ → List ℕ} {a i : γ → ℕ} (h : PT pr E parEnc)
    (hp : PT p E (encList encNat)) (ha : PT a E encNat) (hi : PT i E encNat) :
    PT (fun x => rcFr (pr x) (p x) (a x) (i x)) E encNat := by
  unfold rcFr; exact bsub (dget_pt h ha hi) (getDNat hp ha)
theorem wEx_pt {pr : γ → Par} {sig p : γ → List ℕ} {a b : γ → ℕ} (h : PT pr E parEnc)
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat)) (ha : PT a E encNat)
    (hb : PT b E encNat) : PT (fun x => wEx (pr x) (sig x) (p x) (a x) (b x)) E encNat := by
  unfold wEx; exact badd (bmul (K2_pt h) (rcEx_pt h hs hp ha hb)) (bconst 1)
theorem wFr_pt {pr : γ → Par} {p : γ → List ℕ} {a i : γ → ℕ} (h : PT pr E parEnc)
    (hp : PT p E (encList encNat)) (ha : PT a E encNat) (hi : PT i E encNat) :
    PT (fun x => wFr (pr x) (p x) (a x) (i x)) E encNat := by
  unfold wFr; exact badd (bmul (K2_pt h) (rcFr_pt h hp ha hi)) (bconst 1)
theorem infD_pt {pr : γ → Par} {p : γ → List ℕ} (h : PT pr E parEnc)
    (hp : PT p E (encList encNat)) : PT (fun x => infD (pr x) (p x)) E encNat := by
  unfold infD
  exact badd (bmul (badd (pr_nB h) (bconst 2))
    (badd (bmul (K2_pt h) (badd (binary_sum.comp' hp) (big_pt h))) (bconst 1))) (bconst 1)
theorem encNat_len_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply]
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h
theorem min_step_pt : PT (fun q : ℕ × ℕ => min q.1 q.2) (encPair encNat encNat) encNat :=
  bmin (fst _ _) (snd _ _)
theorem foldl_min_pt {l : γ → List ℕ} {i : γ → ℕ} (hl : PT l E (encList encNat))
    (hi : PT i E encNat) : PT (fun x => (l x).foldl min (i x)) E encNat :=
  foldl_of_bounded_growth (growth := 0) hl hi min_step_pt (fun s v => by
    simpa using encNat_len_mono (min_le_left s v))
theorem relax1_pt {pr : γ → Par} {u : γ → ℕ} {sig p : γ → List ℕ} {ans : γ → List Bool}
    {st : γ → List ℕ × ℕ} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) (hst : PT st E (encPair (encList encNat) encNat)) :
    PT (fun x => (List.range (pr x).n).map fun b =>
      (((List.range (pr x).n).filter fun a => exch (pr x) (u x) (sig x) (ans x) a b).map
        fun a => (st x).1.getD a 0 + wEx (pr x) (sig x) (p x) a b).foldl min ((st x).1.getD b 0))
      E (encList encNat) := by
  refine mapWithInput (range.comp' (pr_n h)) ?_
  have h1 : PT (fun q : γ × ℕ => pr q.1) (encPair E encUnary) parEnc := h.comp' (fst _ _)
  have hu1 : PT (fun q : γ × ℕ => u q.1) (encPair E encUnary) encNat := hu.comp' (fst _ _)
  have hs1 : PT (fun q : γ × ℕ => sig q.1) (encPair E encUnary) (encList encNat) := hs.comp' (fst _ _)
  have hp1 : PT (fun q : γ × ℕ => p q.1) (encPair E encUnary) (encList encNat) := hp.comp' (fst _ _)
  have hans1 : PT (fun q : γ × ℕ => ans q.1) (encPair E encUnary) (encList encBool) :=
    hans.comp' (fst _ _)
  have hst1 : PT (fun q : γ × ℕ => (st q.1).1) (encPair E encUnary) (encList encNat) :=
    (fst _ _).comp' (hst.comp' (fst _ _))
  have hb1 : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  refine foldl_min_pt ?_ (getDNat hst1 hb1)
  have hf : PT (fun q : γ × ℕ => (List.range (pr q.1).n).filter fun a =>
      exch (pr q.1) (u q.1) (sig q.1) (ans q.1) a q.2) (encPair E encUnary) (encList encUnary) := by
    refine filterWithInput (range.comp' (pr_n h1)) ?_
    exact exch_pt (h1.comp' (fst _ _)) (hu1.comp' (fst _ _)) (hs1.comp' (fst _ _))
      (hans1.comp' (fst _ _)) (bnat_unary (snd _ _)) (hb1.comp' (fst _ _))
  refine mapWithInput hf ?_
  exact badd (getDNat (hst1.comp' (fst _ _)) (bnat_unary (snd _ _)))
    (wEx_pt (h1.comp' (fst _ _)) (hs1.comp' (fst _ _)) (hp1.comp' (fst _ _))
      (bnat_unary (snd _ _)) (hb1.comp' (fst _ _)))
theorem relax2_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool}
    {st : γ → List ℕ × ℕ} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) (hst : PT st E (encPair (encList encNat) encNat)) :
    PT (fun x => (((List.range (pr x).n).flatMap fun a =>
        ((List.range ((pr x).m + 1)).filter fun i => free (pr x) (u x) (X x) (sig x) (ans x) a i).map
          fun i => (st x).1.getD a 0 + wFr (pr x) (p x) a i)).foldl min (st x).2) E encNat := by
  refine foldl_min_pt ?_ ((snd _ _).comp' hst)
  refine flatMapWithInput (range.comp' (pr_n h)) ?_
  have h1 : PT (fun q : γ × ℕ => pr q.1) (encPair E encUnary) parEnc := h.comp' (fst _ _)
  have hu1 : PT (fun q : γ × ℕ => u q.1) (encPair E encUnary) encNat := hu.comp' (fst _ _)
  have hX1 : PT (fun q : γ × ℕ => X q.1) (encPair E encUnary) (encList encBool) := hX.comp' (fst _ _)
  have hs1 : PT (fun q : γ × ℕ => sig q.1) (encPair E encUnary) (encList encNat) := hs.comp' (fst _ _)
  have hp1 : PT (fun q : γ × ℕ => p q.1) (encPair E encUnary) (encList encNat) := hp.comp' (fst _ _)
  have hans1 : PT (fun q : γ × ℕ => ans q.1) (encPair E encUnary) (encList encBool) :=
    hans.comp' (fst _ _)
  have hst1 : PT (fun q : γ × ℕ => (st q.1).1) (encPair E encUnary) (encList encNat) :=
    (fst _ _).comp' (hst.comp' (fst _ _))
  have ha1 : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  have hf : PT (fun q : γ × ℕ => (List.range ((pr q.1).m + 1)).filter fun i =>
      free (pr q.1) (u q.1) (X q.1) (sig q.1) (ans q.1) q.2 i) (encPair E encUnary)
      (encList encUnary) := by
    refine filterWithInput (range.comp' (unary_add.comp' ((pr_m h1).prod (const 1)))) ?_
    exact free_pt (h1.comp' (fst _ _)) (hu1.comp' (fst _ _)) (hX1.comp' (fst _ _))
      (hs1.comp' (fst _ _)) (hans1.comp' (fst _ _)) (ha1.comp' (fst _ _)) (bnat_unary (snd _ _))
  refine mapWithInput hf ?_
  exact badd (getDNat (hst1.comp' (fst _ _)) (ha1.comp' (fst _ _)))
    (wFr_pt (h1.comp' (fst _ _)) (hp1.comp' (fst _ _)) (ha1.comp' (fst _ _))
      (bnat_unary (snd _ _)))
theorem relax_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool}
    {st : γ → List ℕ × ℕ} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) (hst : PT st E (encPair (encList encNat) encNat)) :
    PT (fun x => relax (pr x) (u x) (X x) (sig x) (p x) (ans x) (st x)) E
      (encPair (encList encNat) encNat) := by
  unfold relax
  exact (relax1_pt h hu hs hp hans hst).prod (relax2_pt h hu hX hs hp hans hst)
theorem foldl_min_le (l : List ℕ) (i : ℕ) : l.foldl min i ≤ i := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => exact (ih (min i a)).trans (min_le_left _ _)
theorem getD_le_of_forall {l : List ℕ} {D : ℕ} (h : ∀ v ∈ l, v ≤ D) (b : ℕ) : l.getD b 0 ≤ D := by
  rw [List.getD_eq_getElem?_getD]
  cases hb : l[b]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hb)
theorem relax_inv (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (D : ℕ) (st : List ℕ × ℕ) (h1 : ∀ v ∈ st.1, v ≤ D) (h2 : st.2 ≤ D) :
    (∀ v ∈ (relax pr u X sig p ans st).1, v ≤ D) ∧ (relax pr u X sig p ans st).2 ≤ D ∧
      (relax pr u X sig p ans st).1.length = pr.n := by
  refine ⟨?_, (foldl_min_le _ _).trans h2, by simp [relax]⟩
  intro v hv
  simp only [relax, List.mem_map, List.mem_range] at hv
  obtain ⟨b, -, rfl⟩ := hv
  exact (foldl_min_le _ _).trans (getD_le_of_forall h1 b)
theorem encList_nat_le {l : List ℕ} {D : ℕ} (h : ∀ v ∈ l, v ≤ D) :
    (encList encNat l).length ≤ l.length * (2 * (encNat D).length + 1) :=
  length_encList_le encNat l fun a ha => encNat_len_mono (h a ha)
abbrev BFPar := Par × ℕ × List Bool × List ℕ × List ℕ × List Bool
def bfParEnc : BFPar ↪ List Bool :=
  encPair parEnc (encPair encNat (encPair (encList encBool) (encPair (encList encNat)
    (encPair (encList encNat) (encList encBool)))))
def relaxP (q : BFPar) (st : List ℕ × ℕ) : List ℕ × ℕ :=
  relax q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 st
theorem relaxP_pt : PT (fun q : BFPar × (List ℕ × ℕ) => relaxP q.1 q.2)
    (encPair bfParEnc (encPair (encList encNat) encNat)) (encPair (encList encNat) encNat) := by
  unfold relaxP bfParEnc
  have hq : PT (fun q : BFPar × (List ℕ × ℕ) => q.1)
    (encPair bfParEnc (encPair (encList encNat) encNat)) bfParEnc := fst _ _
  unfold bfParEnc at hq
  exact relax_pt ((fst _ _).comp' hq) ((fst _ _).comp' ((snd _ _).comp' hq))
    ((fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq)))
    ((fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq))))
    ((fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq)))))
    ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq)))))
    (snd _ _)
theorem bf_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) :
    PT (fun x => bf (pr x) (u x) (X x) (sig x) (p x) (ans x)) E
      (encPair (encList encNat) encNat) := by
  have hpar : PT (fun x => ((pr x, u x, X x, sig x, p x, ans x) : BFPar)) E bfParEnc := by
    unfold bfParEnc
    exact h.prod (hu.prod (hX.prod (hs.prod (hp.prod hans))))
  have hinit : PT (fun x => ((List.range (pr x).n).map (fun j => if j = u x then 0 else infD (pr x) (p x)),
      infD (pr x) (p x))) E (encPair (encList encNat) encNat) := by
    refine prod (mapWithInput (range.comp' (pr_n h)) ?_) (infD_pt h hp)
    exact ite_decide (beqn (bnat_unary (snd _ _)) (hu.comp' (fst _ _))) (bconst 0)
      (infD_pt (h.comp' (fst _ _)) (hp.comp' (fst _ _)))
  have hcount : PT (fun x => (pr x).n + 2) E encUnary := unary_add.comp' ((pr_n h).prod (const 2))
  have hD := infD_pt h hp
  have key := iterateWith (step := relaxP) hpar hcount hinit relaxP_pt
    (bound := fun x => 2 * ((pr x).n * (2 * (encNat (infD (pr x) (p x))).length + 1)) + 1 +
      (encNat (infD (pr x) (p x))).length)
    ((((PolyBounded.const 2).mul ((polyBounded (pr_n h)).mul
      (((PolyBounded.const 2).mul hD.polyBounded_length).add (.const 1)))).add
      (PolyBounded.const 1)).add hD.polyBounded_length)
    (by
      intro x i _
      set D := infD (pr x) (p x)
      have inv : ∀ k, (∀ v ∈ ((relaxP (pr x, u x, X x, sig x, p x, ans x))^[k]
          ((List.range (pr x).n).map (fun j => if j = u x then 0 else D), D)).1, v ≤ D) ∧
          ((relaxP (pr x, u x, X x, sig x, p x, ans x))^[k]
          ((List.range (pr x).n).map (fun j => if j = u x then 0 else D), D)).2 ≤ D ∧
          ((relaxP (pr x, u x, X x, sig x, p x, ans x))^[k]
          ((List.range (pr x).n).map (fun j => if j = u x then 0 else D), D)).1.length = (pr x).n := by
        intro k
        induction k with
        | zero =>
          refine ⟨?_, le_rfl, by simp⟩
          intro v hv
          simp only [Function.iterate_zero, id, List.mem_map, List.mem_range] at hv
          obtain ⟨j, -, rfl⟩ := hv
          split_ifs <;> simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact relax_inv _ _ _ _ _ _ D _ ih.1 ih.2.1
      obtain ⟨h1, h2, h3⟩ := inv i
      rw [length_encPair]
      have := encList_nat_le h1
      rw [h3] at this
      have h4 := encNat_len_mono h2
      omega)
  exact key
theorem newPrices_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) :
    PT (fun x => newPrices (pr x) (u x) (X x) (sig x) (p x) (ans x)) E (encList encNat) := by
  unfold newPrices
  refine mapWithInput (range.comp' (pr_n h)) ?_
  have h1 : PT (fun q : γ × ℕ => pr q.1) (encPair E encUnary) parEnc := h.comp' (fst _ _)
  have hp1 : PT (fun q : γ × ℕ => p q.1) (encPair E encUnary) (encList encNat) := hp.comp' (fst _ _)
  have hr := (bf_pt h hu hX hs hp hans).comp' (fst (β₁ := γ) (β₂ := ℕ) E encUnary)
  have ha : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  have hr1 := getDNat ((fst _ _).comp' hr) ha
  exact badd (getDNat hp1 ha) (ite_decide (blt hr1 (infD_pt h1 hp1))
    (bmin (bsub (bdiv ((snd _ _).comp' hr) (K2_pt h1)) (bdiv hr1 (K2_pt h1))) (big_pt h1))
    (bconst 0))
theorem pathEnd_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) :
    PT (fun x => pathEnd (pr x) (u x) (X x) (sig x) (p x) (ans x)) E (encPair encNat encNat) := by
  unfold pathEnd
  have hl : PT (fun x => (List.range (pr x).n).flatMap fun a =>
      (List.range ((pr x).m + 1)).map fun i => (a, i)) E (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp' (pr_n h)) ?_
    refine mapWithInput (range.comp' (unary_add.comp' ((pr_m (h.comp' (fst _ _))).prod (const 1)))) ?_
    exact (bnat_unary ((snd _ _).comp' (fst _ _))).prod (bnat_unary (snd _ _))
  have hr := (bf_pt h hu hX hs hp hans).comp' (fst (β₁ := γ) (β₂ := ℕ × ℕ) E (encPair encNat encNat))
  have h1 : PT (fun q : γ × (ℕ × ℕ) => pr q.1) (encPair E (encPair encNat encNat)) parEnc :=
    h.comp' (fst _ _)
  have ha : PT (fun q : γ × (ℕ × ℕ) => q.2.1) (encPair E (encPair encNat encNat)) encNat :=
    (fst _ _).comp' (snd _ _)
  have hi : PT (fun q : γ × (ℕ × ℕ) => q.2.2) (encPair E (encPair encNat encNat)) encNat :=
    (snd _ _).comp' (snd _ _)
  refine optionGetDWithInput (findWithInput hl ?_) (hu.prod (pr_mB h))
  exact band (free_pt h1 (hu.comp' (fst _ _)) (hX.comp' (fst _ _))
      (hs.comp' (fst _ _)) (hans.comp' (fst _ _)) ha hi)
    (beqn (badd (getDNat ((fst _ _).comp' hr) ha) (wFr_pt h1 (hp.comp' (fst _ _)) ha hi))
      ((snd _ _).comp' hr))
abbrev BS := ℕ × List (ℕ × ℕ) × Bool
def bsEnc : BS ↪ List Bool := encPair encNat (encPair (encList (encPair encNat encNat)) encBool)
theorem backStep_pt {pr : γ → Par} {u : γ → ℕ} {sig p : γ → List ℕ}
    {ans : γ → List Bool} {δ : γ → List ℕ} {st : γ → BS} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) (hδ : PT δ E (encList encNat)) (hst : PT st E bsEnc) :
    PT (fun x => backStep (pr x) (u x) (sig x) (p x) (ans x) (δ x) (st x)) E bsEnc := by
  unfold backStep
  unfold bsEnc at hst ⊢
  have hs1 : PT (fun x => (st x).1) E encNat := (fst _ _).comp' hst
  have hs2 : PT (fun x => (st x).2.1) E (encList (encPair encNat encNat)) :=
    (fst _ _).comp' ((snd _ _).comp' hst)
  have hs3 : PT (fun x => (st x).2.2) E encBool := (snd _ _).comp' ((snd _ _).comp' hst)
  refine ite_decide (decide_eq' hs3 (const true)) hst ?_
  have hfind : PT (fun x => (List.range (pr x).n).find? fun a =>
      exch (pr x) (u x) (sig x) (ans x) a (st x).1 &&
        decide ((δ x).getD a 0 + wEx (pr x) (sig x) (p x) a (st x).1 = (δ x).getD (st x).1 0))
      E (encOption encUnary) := by
    refine findWithInput (range.comp' (pr_n h)) ?_
    have ha : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
    have h1 : PT (fun q : γ × ℕ => pr q.1) (encPair E encUnary) parEnc := h.comp' (fst _ _)
    exact band (exch_pt h1 (hu.comp' (fst _ _)) (hs.comp' (fst _ _)) (hans.comp' (fst _ _)) ha
        (hs1.comp' (fst _ _)))
      (beqn (badd (getDNat (hδ.comp' (fst _ _)) ha)
          (wEx_pt h1 (hs.comp' (fst _ _)) (hp.comp' (fst _ _)) ha (hs1.comp' (fst _ _))))
        (getDNat (hδ.comp' (fst _ _)) (hs1.comp' (fst _ _))))
  refine optionElimWithInput hfind (hs1.prod (hs2.prod (const true))) ?_
  have ha : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  exact ha.prod ((listAppend' (hs2.comp' (fst _ _))
    (cons' (ha.prod (sat_pt (pr_mB (h.comp' (fst _ _))) (hs.comp' (fst _ _)) (hs1.comp' (fst _ _))))
      (const []))).prod (beqn ha (hu.comp' (fst _ _))))
abbrev BSPar := Par × ℕ × List ℕ × List ℕ × List Bool × List ℕ
def bsParEnc : BSPar ↪ List Bool :=
  encPair parEnc (encPair encNat (encPair (encList encNat) (encPair (encList encNat)
    (encPair (encList encBool) (encList encNat)))))
def backStepP (q : BSPar) (s : BS) : BS :=
  backStep q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 s
theorem backStepP_pt : PT (fun q : BSPar × BS => backStepP q.1 q.2) (encPair bsParEnc bsEnc) bsEnc := by
  unfold backStepP
  have hq : PT (fun q : BSPar × BS => q.1) (encPair bsParEnc bsEnc) bsParEnc := fst _ _
  unfold bsParEnc at hq
  exact backStep_pt ((fst _ _).comp' hq) ((fst _ _).comp' ((snd _ _).comp' hq))
    ((fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq)))
    ((fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq))))
    ((fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq)))))
    ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hq)))))
    (snd _ _)
theorem sat_le (m : ℕ) (sig : List ℕ) (j : ℕ) : sat m sig j ≤ m + 1 + sig.sum := by
  unfold sat
  rw [List.getD_eq_getElem?_getD]
  cases hj : sig[j]? with
  | none => simp
  | some v =>
    have := List.le_sum_of_mem (List.mem_of_getElem? hj)
    simp only [Option.getD_some]; omega
theorem backStepP_growth (q : BSPar) (s : BS) :
    (bsEnc (backStepP q s)).length ≤ (bsEnc s).length +
      (10 * (encNat q.1.n).length + 4 * (encNat (q.1.m + 1 + q.2.2.1.sum)).length + 6) := by
  unfold backStepP backStep
  split_ifs with hd
  · omega
  · cases hf : (List.range q.1.n).find? (fun a => exch q.1 q.2.1 q.2.2.1 q.2.2.2.2.1 a s.1 &&
        decide (q.2.2.2.2.2.getD a 0 + wEx q.1 q.2.2.1 q.2.2.2.1 a s.1 = q.2.2.2.2.2.getD s.1 0)) with
    | none =>
      simp only [Option.elim_none]
      unfold bsEnc
      simp only [length_encPair, encBool_apply, List.length_singleton]
      omega
    | some a =>
      simp only [Option.elim_some]
      have ha : a < q.1.n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have h1 := encNat_len_mono ha.le
      have h2 := encNat_len_mono (sat_le q.1.m q.2.2.1 s.1)
      unfold bsEnc
      simp only [length_encPair, length_encList, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, encBool_apply, List.length_singleton]
      omega
theorem pathUpdates_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) :
    PT (fun x => pathUpdates (pr x) (u x) (X x) (sig x) (p x) (ans x)) E
      (encList (encPair encNat encNat)) := by
  unfold pathUpdates
  have hbf := bf_pt h hu hX hs hp hans
  have hpe := pathEnd_pt h hu hX hs hp hans
  have hpar : PT (fun x => ((pr x, u x, sig x, p x, ans x,
      (bf (pr x) (u x) (X x) (sig x) (p x) (ans x)).1) : BSPar)) E bsParEnc := by
    unfold bsParEnc
    exact h.prod (hu.prod (hs.prod (hp.prod (hans.prod ((fst _ _).comp' hbf)))))
  have hinit : PT (fun x => (((pathEnd (pr x) (u x) (X x) (sig x) (p x) (ans x)).1,
      [pathEnd (pr x) (u x) (X x) (sig x) (p x) (ans x)],
      decide ((pathEnd (pr x) (u x) (X x) (sig x) (p x) (ans x)).1 = u x)) : BS)) E bsEnc := by
    unfold bsEnc
    exact ((fst _ _).comp' hpe).prod ((cons' hpe (const [])).prod (beqn ((fst _ _).comp' hpe) hu))
  have hit := iterateWith_of_bounded_growth (step := backStepP) hpar (pr_n h) hinit backStepP_pt
    (growth := fun x => 10 * (encNat (pr x).n).length +
      4 * (encNat ((pr x).m + 1 + (sig x).sum)).length + 6)
    ((((PolyBounded.const 10).mul (pr_nB h).polyBounded_length).add
      ((PolyBounded.const 4).mul (badd (badd (pr_mB h) (bconst 1))
        (binary_sum.comp' hs)).polyBounded_length)).add (.const 6))
    (fun x st => backStepP_growth _ st)
  unfold bsEnc at hit
  exact (fst _ _).comp' ((snd _ _).comp' hit)
theorem optMapGetD {α : Type} (o : Option (α × ℕ)) (d : ℕ) :
    (o.map Prod.snd).getD d = o.elim d Prod.snd := by cases o <;> rfl
theorem augSig_pt {pr : γ → Par} {u : γ → ℕ} {X : γ → List Bool} {sig p : γ → List ℕ}
    {ans : γ → List Bool} (h : PT pr E parEnc) (hu : PT u E encNat)
    (hX : PT X E (encList encBool))
    (hs : PT sig E (encList encNat)) (hp : PT p E (encList encNat))
    (hans : PT ans E (encList encBool)) :
    PT (fun x => augSig (pr x) (u x) (X x) (sig x) (p x) (ans x)) E (encList encNat) := by
  unfold augSig
  simp only [optMapGetD]
  refine mapWithInput (range.comp' (pr_n h)) ?_
  have hups := (pathUpdates_pt h hu hX hs hp hans).comp' (fst (β₁ := γ) (β₂ := ℕ) E encUnary)
  have hj : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  refine optionElimWithInput (findWithInput hups ?_)
    (sat_pt (pr_mB (h.comp' (fst _ _))) (hs.comp' (fst _ _)) hj) ((snd _ _).comp' (snd _ _))
  exact beqn ((fst _ _).comp' (snd _ _)) (hj.comp' (fst _ _))
theorem toggle_pt {m : γ → ℕ} {S : γ → List Bool} {c : γ → ℕ} (hm : PT m E encUnary)
    (hS : PT S E (encList encBool)) (hc : PT c E encNat) :
    PT (fun x => toggle (m x) (S x) (c x)) E (encList encBool) := by
  unfold toggle
  refine mapWithInput (range.comp' hm) ?_
  have hi : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  have hg := getDBool (hS.comp' (fst _ _)) hi
  exact ite_decide (beqn hi (hc.comp' (fst _ _))) (bnot hg) hg
theorem score_pt (a b : ℕ) {pr : γ → Par} {X : γ → List Bool} {sig : γ → List ℕ}
    (h : PT pr E parEnc) (hX : PT X E (encList encBool)) (hs : PT sig E (encList encNat)) :
    PT (fun x => score a b (pr x) (X x) (sig x)) E encNat := by
  unfold score
  have hl : PT (fun x => (List.range (pr x).n).map fun j => dget (pr x) j (sat (pr x).m (sig x) j))
      E (encList encNat) := by
    refine mapWithInput (range.comp' (pr_n h)) ?_
    have hj : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
    exact dget_pt (h.comp' (fst _ _)) hj (sat_pt (pr_mB (h.comp' (fst _ _))) (hs.comp' (fst _ _)) hj)
  exact badd (bmul (bconst b) (binary_sum.comp' hl))
    (bmul (bmul (bconst a) (pr_F0 h)) (bnat_unary (countWithInput hX (const true))))
theorem feasSig_pt {pr : γ → Par} {sig : γ → List ℕ}
    (h : PT pr E parEnc) (hs : PT sig E (encList encNat)) :
    PT (fun x => feasSig (pr x) (sig x)) E encBool := by
  unfold feasSig
  refine allWithInput (range.comp' (pr_n h)) ?_
  have hj : PT (fun q : γ × ℕ => q.2) (encPair E encUnary) encNat := bnat_unary (snd _ _)
  exact blt (sat_pt (pr_mB (h.comp' (fst _ _))) (hs.comp' (fst _ _)) hj) (pr_mB (h.comp' (fst _ _)))
theorem finalize_pt (a b : ℕ) {pr : γ → Par} {ctl : γ → Ctl} {cur : γ → Cur} {X : γ → List Bool}
    {sig : γ → List ℕ} (h : PT pr E parEnc) (hctl : PT ctl E ctlEnc) (hcur : PT cur E curEnc)
    (hX : PT X E (encList encBool)) (hs : PT sig E (encList encNat)) :
    PT (fun x => finalize a b (pr x) (ctl x) (cur x) (X x) (sig x)) E
      (encPair ctlEnc (encPair curEnc candEnc)) := by
  unfold finalize
  dsimp only
  unfold ctlEnc at hctl ⊢
  unfold curEnc at hcur ⊢
  unfold candEnc
  have hc0 : PT (fun x => (ctl x).1) E encNat := (fst _ _).comp' hctl
  have hc1 : PT (fun x => (ctl x).2.1) E encNat := (fst _ _).comp' ((snd _ _).comp' hctl)
  have hc3 : PT (fun x => (ctl x).2.2.2.1) E encBool :=
    (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hctl)))
  have hcs : PT (fun x => (cur x).2.1) E encNat := (fst _ _).comp' ((snd _ _).comp' hcur)
  have hsc := score_pt a b h hX hs
  have himp : PT (fun x => feasSig (pr x) (sig x) &&
      decide ((pr x).K * score a b (pr x) (X x) (sig x) < ((pr x).K - 1) * (cur x).2.1)) E encBool :=
    band (feasSig_pt h hs) (blt (bmul (pr_K h) hsc) (bmul (bsub (pr_K h) (bconst 1)) hcs))
  have hcur' := ite_decide (decide_eq' himp (const true)) (hX.prod (hsc.prod hs)) hcur
  have hinit : PT (fun x => decide ((ctl x).2.1 = (pr x).m)) E encBool := beqn hc1 (pr_mB h)
  have hmoved := band (bnot hinit) (bor hc3 himp)
  have hc' := ite_decide (decide_eq' hinit (const true)) (bconst 0) (badd hc1 (bconst 1))
  have hrep1 : PT (fun x => List.replicate (pr x).n ((pr x).m + 1)) E (encList encNat) :=
    replicate (pr_n h) (badd (pr_mB h) (bconst 1))
  have hrep0 : PT (fun x => List.replicate (pr x).n 0) E (encList encNat) :=
    replicate (pr_n h) (bconst 0)
  have hS' := (fst _ _).comp' hcur'
  have hfresh := (toggle_pt (pr_m h) hS' hc').prod (hrep1.prod hrep0)
  exact ite_decide (blt hc' (pr_mB h))
    ((hc0.prod (hc'.prod ((bconst 0).prod (hmoved.prod (const false))))).prod (hcur'.prod hfresh))
    (ite_decide (decide_eq' (bor (bnot hmoved) (ble (pr_Niter h) (badd hc0 (bconst 1)))) (const true))
      ((hc0.prod (hc'.prod ((bconst 0).prod (hmoved.prod (const true))))).prod (hcur'.prod hfresh))
      (((badd hc0 (bconst 1)).prod ((bconst 0).prod ((bconst 0).prod ((const false).prod
        (const false))))).prod (hcur'.prod ((toggle_pt (pr_m h) hS' (bconst 0)).prod
          (hrep1.prod hrep0)))))
end FacilityIncompatibilities.UniformMatroid.LS.PM
namespace FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
theorem macroStep_poly (a b : ℕ) :
    ComputableTidilyInPolyTime (fun p : List Bool × MS => macroStep a b p.1 p.2)
      (encPair (encList encBool) msEnc) msEnc := by
  open PM ComputableTidilyInPolyTime in
  unfold macroStep
  dsimp only
  have hst : PT (fun q : List Bool × MS => q.2) (encPair (encList encBool) msEnc) msEnc := snd _ _
  have hans : PT (fun q : List Bool × MS => q.1) (encPair (encList encBool) msEnc)
    (encList encBool) := fst _ _
  unfold msEnc at hst ⊢
  have h : PT (fun q : List Bool × MS => q.2.1) _ parEnc := (fst _ _).comp' hst
  have hctl : PT (fun q : List Bool × MS => q.2.2.1) _ ctlEnc := (fst _ _).comp' ((snd _ _).comp' hst)
  have hcur : PT (fun q : List Bool × MS => q.2.2.2.1) _ curEnc :=
    (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hst))
  have hcand : PT (fun q : List Bool × MS => q.2.2.2.2) _ candEnc :=
    (snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hst))
  unfold ctlEnc at hctl
  unfold candEnc at hcand
  have hc0 : PT (fun q : List Bool × MS => q.2.2.1.1) _ encNat := (fst _ _).comp' hctl
  have hc1 : PT (fun q : List Bool × MS => q.2.2.1.2.1) _ encNat :=
    (fst _ _).comp' ((snd _ _).comp' hctl)
  have hu : PT (fun q : List Bool × MS => q.2.2.1.2.2.1) _ encNat :=
    (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hctl))
  have hc3 : PT (fun q : List Bool × MS => q.2.2.1.2.2.2.1) _ encBool :=
    (fst _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hctl)))
  have hdone : PT (fun q : List Bool × MS => q.2.2.1.2.2.2.2) _ encBool :=
    (snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' ((snd _ _).comp' hctl)))
  have hX : PT (fun q : List Bool × MS => q.2.2.2.2.1) _ (encList encBool) := (fst _ _).comp' hcand
  have hsig : PT (fun q : List Bool × MS => q.2.2.2.2.2.1) _ (encList encNat) :=
    (fst _ _).comp' ((snd _ _).comp' hcand)
  have hp : PT (fun q : List Bool × MS => q.2.2.2.2.2.2) _ (encList encNat) :=
    (snd _ _).comp' ((snd _ _).comp' hcand)
  have hlt := blt hu (pr_nB h)
  have hsig' := ite_decide hlt (augSig_pt h hu hX hsig hp hans) hsig
  have hp' := ite_decide hlt (newPrices_pt h hu hX hsig hp hans) hp
  have hfin := finalize_pt a b h (by unfold ctlEnc; exact hctl) hcur hX hsig'
  unfold ctlEnc candEnc at hfin
  exact ite_decide (decide_eq' hdone (const true)) hst
    (ite_decide (blt (badd hu (bconst 1)) (pr_nB h))
      (h.prod ((hc0.prod (hc1.prod ((badd hu (bconst 1)).prod (hc3.prod (const false))))).prod
        (hcur.prod (hX.prod (hsig'.prod hp')))))
      (h.prod hfin))
end FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (a b : ℕ) :
    ComputableTidilyInPolyTime (fun p : List Bool × MS => macroStep a b p.1 p.2)
      (encPair (encList encBool) msEnc) msEnc := by
  apply FacilityIncompatibilities.UniformMatroid.LS.macroStep_poly <;> assumption
