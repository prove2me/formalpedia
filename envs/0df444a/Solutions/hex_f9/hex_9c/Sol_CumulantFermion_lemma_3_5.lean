-- Prove2me | solution 1 for CumulantFermion.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:38:04.728753+00:00
-- url     : https://prove2.me/submissions/8ee56fbd-a402-4425-8a08-539c71b16d31

import Mathlib
import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green
import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound
import Theorems.hex_00.hex_41.Thm_CumulantFermion_lemma_4_7
import Theorems.hex_61.hex_0b.Thm_CumulantFermion_lemma_4_5

set_option autoImplicit false

noncomputable section

namespace GG

open scoped ComplexConjugate

variable {N : ℕ}

/-- states of the fermionic Fock space over `ℂ^N`: coefficient functions on occupation sets -/
abbrev St (N : ℕ) := Finset (Fin N) → ℂ

/-- Jordan–Wigner sign -/
def sg (i : Fin N) (S : Finset (Fin N)) : ℂ := (-1) ^ (S.filter (· < i)).card

lemma sg_mul_self (i : Fin N) (S : Finset (Fin N)) : sg i S * sg i S = 1 := by
  simp only [sg, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma filter_insert_self (i : Fin N) (S : Finset (Fin N)) :
    (insert i S).filter (· < i) = S.filter (· < i) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · subst h1; exact absurd h2 (lt_irrefl _)
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩

lemma sg_insert_self (i : Fin N) (S : Finset (Fin N)) : sg i (insert i S) = sg i S := by
  simp only [sg, filter_insert_self]

lemma sg_erase_self (i : Fin N) (S : Finset (Fin N)) : sg i (S.erase i) = sg i S := by
  unfold sg; congr 2
  ext j; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨ne_of_lt h2, h1⟩, h2⟩

lemma sg_insert_ne {i j : Fin N} {S : Finset (Fin N)} (hj : j ∉ S) :
    sg i (insert j S) = (if j < i then -1 else 1) * sg i S := by
  unfold sg
  by_cases hji : j < i
  · rw [if_pos hji, Finset.filter_insert, if_pos hji, Finset.card_insert_of_notMem
      (by simp [hj]), pow_succ]; ring
  · rw [if_neg hji, Finset.filter_insert, if_neg hji, one_mul]

lemma sg_erase_ne {i j : Fin N} {S : Finset (Fin N)} (hj : j ∈ S) :
    sg i (S.erase j) = (if j < i then -1 else 1) * sg i S := by
  have h := sg_insert_ne (i := i) (S := S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> ring

/-- creation operator of the basis mode `i` -/
def crF (i : Fin N) (ψ : St N) : St N := fun S => if i ∈ S then sg i S * ψ (S.erase i) else 0

/-- annihilation operator of the basis mode `i` -/
def anF (i : Fin N) (ψ : St N) : St N := fun S => if i ∈ S then 0 else sg i S * ψ (insert i S)

lemma car_basis (i j : Fin N) (ψ : St N) (S : Finset (Fin N)) :
    anF i (crF j ψ) S + crF j (anF i ψ) S = if i = j then ψ S else 0 := by
  simp only [anF, crF]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hi : i ∈ S
    · simp only [hi, if_true, Finset.notMem_erase, if_false, Finset.insert_erase hi,
        sg_erase_self, zero_add]
      rw [← mul_assoc, sg_mul_self, one_mul]
    · simp only [hi, if_false, Finset.mem_insert_self, if_true, Finset.erase_insert hi,
        sg_insert_self, add_zero]
      rw [← mul_assoc, sg_mul_self, one_mul]
  · rw [if_neg hij]
    by_cases hi : i ∈ S
    · have : ¬ (i ∈ S.erase j) → False := fun h => h (Finset.mem_erase.mpr ⟨hij, hi⟩)
      simp only [hi, if_true]
      by_cases hj : j ∈ S
      · simp only [hj, if_true, Finset.mem_erase, ne_eq, hij, not_false_eq_true, true_and,
          if_true, zero_add]
        simp only [hi, if_true, mul_zero]
      · simp [hj]
    · by_cases hj : j ∈ S
      · have hji : j ≠ i := fun h => hij h.symm
        simp only [hi, if_false, Finset.mem_insert, hji, false_or, hj, if_true,
          Finset.mem_erase, ne_eq, hij, not_false_eq_true, true_and]
        rw [Finset.erase_insert_of_ne hij, sg_insert_ne hi, sg_erase_ne hj]
        rcases lt_or_gt_of_ne hij with h | h
        · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
        · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hi, hj, hji]


/-- creation operator of a vector -/
def creV (v : Fin N → ℂ) (ψ : St N) : St N := fun S => ∑ i, v i * crF i ψ S

/-- annihilation operator of a vector -/
def annV (w : Fin N → ℂ) (ψ : St N) : St N := fun S => ∑ i, conj (w i) * anF i ψ S

/-- inner product of states -/
def ip (φ ψ : St N) : ℂ := ∑ S, conj (φ S) * ψ S

/-- inner product of vectors (conjugate-linear in the first argument) -/
def vip (w v : Fin N → ℂ) : ℂ := ∑ i, conj (w i) * v i

def nsq (ψ : St N) : ℝ := ∑ S, ‖ψ S‖ ^ 2

def vnsq (v : Fin N → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def vac : St N := fun S => if S = ∅ then 1 else 0

lemma crF_sum (i : Fin N) (c : Fin N → ℂ) (φ : Fin N → St N) (S : Finset (Fin N)) :
    crF i (fun T => ∑ j, c j * φ j T) S = ∑ j, c j * crF i (φ j) S := by
  simp only [crF]; split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  · simp

lemma anF_sum (i : Fin N) (c : Fin N → ℂ) (φ : Fin N → St N) (S : Finset (Fin N)) :
    anF i (fun T => ∑ j, c j * φ j T) S = ∑ j, c j * anF i (φ j) S := by
  simp only [anF]; split_ifs
  · simp
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring

lemma anF_creV (i : Fin N) (v : Fin N → ℂ) (ψ : St N) (S : Finset (Fin N)) :
    anF i (creV v ψ) S = ∑ j, v j * anF i (crF j ψ) S := anF_sum i v (fun j => crF j ψ) S

lemma crF_annV (j : Fin N) (w : Fin N → ℂ) (ψ : St N) (S : Finset (Fin N)) :
    crF j (annV w ψ) S = ∑ i, conj (w i) * crF j (anF i ψ) S :=
  crF_sum j (fun i => conj (w i)) (fun i => anF i ψ) S

lemma car_vec (w v : Fin N → ℂ) (ψ : St N) (S : Finset (Fin N)) :
    annV w (creV v ψ) S + creV v (annV w ψ) S = vip w v * ψ S := by
  have e1 : annV w (creV v ψ) S = ∑ i, conj (w i) * ∑ j, v j * anF i (crF j ψ) S := by
    simp only [annV, anF_creV]
  have e2 : creV v (annV w ψ) S = ∑ j, v j * ∑ i, conj (w i) * crF j (anF i ψ) S := by
    simp only [creV, crF_annV]
  rw [e1, e2]
  simp_rw [Finset.mul_sum (s := Finset.univ) (f := fun i => conj (w i) * crF _ (anF i ψ) S)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => v j * (conj (w i) * crF j (anF i ψ) S))]
  rw [← Finset.sum_add_distrib]
  have : ∀ i : Fin N, conj (w i) * ∑ j, v j * anF i (crF j ψ) S +
      ∑ j, v j * (conj (w i) * crF j (anF i ψ) S) = conj (w i) * v i * ψ S := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h2 : ∀ j : Fin N, conj (w i) * (v j * anF i (crF j ψ) S) +
        v j * (conj (w i) * crF j (anF i ψ) S) =
        conj (w i) * v j * (anF i (crF j ψ) S + crF j (anF i ψ) S) := by intro j; ring
    simp_rw [h2, car_basis]
    simp
  simp_rw [this]
  simp only [vip, Finset.sum_mul]

lemma conj_sg (i : Fin N) (S : Finset (Fin N)) : conj (sg i S) = sg i S := by
  simp [sg]

/-- the flip involution `S ↦ S Δ {i}` -/
def flip (i : Fin N) : Equiv.Perm (Finset (Fin N)) where
  toFun S := if i ∈ S then S.erase i else insert i S
  invFun S := if i ∈ S then S.erase i else insert i S
  left_inv S := by
    by_cases h : i ∈ S
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]
  right_inv S := by
    by_cases h : i ∈ S
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]

lemma adjoint_basis (i : Fin N) (φ ψ : St N) : ip (crF i φ) ψ = ip φ (anF i ψ) := by
  unfold ip
  rw [← Equiv.sum_comp (flip i) (fun T => conj (φ T) * anF i ψ T)]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [flip, Equiv.coe_fn_mk, crF, anF]
  by_cases h : i ∈ S
  · simp only [h, if_true, Finset.notMem_erase, if_false, Finset.insert_erase h,
      sg_erase_self, map_mul, conj_sg]
    ring
  · simp [h]

lemma ip_conj (φ ψ : St N) : ip φ ψ = conj (ip ψ φ) := by
  simp only [ip, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun S _ => ?_; ring

lemma adjoint_vec (v : Fin N → ℂ) (φ ψ : St N) : ip (creV v φ) ψ = ip φ (annV v ψ) := by
  have h1 : ip (creV v φ) ψ = ∑ i, conj (v i) * ip (crF i φ) ψ := by
    simp only [ip, creV, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => ?_; ring
  have h2 : ip φ (annV v ψ) = ∑ i, conj (v i) * ip φ (anF i ψ) := by
    simp only [ip, annV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => ?_; ring
  rw [h1, h2]
  simp_rw [adjoint_basis]

lemma adjoint_vec' (v : Fin N → ℂ) (φ ψ : St N) : ip (annV v φ) ψ = ip φ (creV v ψ) := by
  rw [ip_conj, ← adjoint_vec, ← ip_conj]

lemma ip_self (ψ : St N) : ip ψ ψ = (nsq ψ : ℂ) := by
  simp only [ip, nsq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.conj_mul']

lemma vip_self (v : Fin N → ℂ) : vip v v = (vnsq v : ℂ) := by
  simp only [vip, vnsq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.conj_mul']

lemma nsq_nonneg (ψ : St N) : 0 ≤ nsq ψ := Finset.sum_nonneg fun _ _ => by positivity

lemma vnsq_nonneg (v : Fin N → ℂ) : 0 ≤ vnsq v := Finset.sum_nonneg fun _ _ => by positivity

lemma nsq_add_nsq (v : Fin N → ℂ) (ψ : St N) :
    nsq (creV v ψ) + nsq (annV v ψ) = vnsq v * nsq ψ := by
  have h : ((nsq (creV v ψ) + nsq (annV v ψ) : ℝ) : ℂ) = ((vnsq v * nsq ψ : ℝ) : ℂ) := by
    push_cast
    rw [← ip_self, ← ip_self, adjoint_vec, adjoint_vec', ← vip_self, ← ip_self]
    simp only [ip, ← Finset.sum_add_distrib, ← mul_add, car_vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_; ring
  exact_mod_cast h

lemma nsq_creV_le (v : Fin N → ℂ) (ψ : St N) : nsq (creV v ψ) ≤ vnsq v * nsq ψ := by
  have := nsq_add_nsq v ψ; have := nsq_nonneg (annV v ψ); linarith

lemma nsq_annV_le (v : Fin N → ℂ) (ψ : St N) : nsq (annV v ψ) ≤ vnsq v * nsq ψ := by
  have := nsq_add_nsq v ψ; have := nsq_nonneg (creV v ψ); linarith

lemma annV_vac (w : Fin N → ℂ) : annV w (vac (N := N)) = 0 := by
  funext S
  simp only [annV, anF, vac, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h1 h2 <;> simp_all

lemma nsq_vac : nsq (vac (N := N)) = 1 := by
  simp only [nsq, vac]
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [hS]) (by simp)]
  simp

lemma ip_vac_creV (v : Fin N → ℂ) (χ : St N) : ip vac (creV v χ) = 0 := by
  rw [← adjoint_vec', annV_vac]
  simp [ip]


/-! ### operator products and Wick's theorem for vacuum amplitudes -/

abbrev Ev (N : ℕ) := Bool × (Fin N → ℂ)

def opE (e : Ev N) : St N → St N := if e.1 then creV e.2 else annV e.2

def prodOps : List (Ev N) → St N → St N
  | [] => id
  | e :: L => opE e ∘ prodOps L

def amp (L : List (Ev N)) : ℂ := ip vac (prodOps L vac)

def cres (L : List (Ev N)) : List (Fin N → ℂ) := L.filterMap (fun e => if e.1 then some e.2 else none)

def anns (L : List (Ev N)) : List (Fin N → ℂ) := L.filterMap (fun e => if e.1 then none else some e.2)

/-- the contraction matrix (rows: annihilators, columns: creators, in operator order) -/
def contr : List (Ev N) → ℕ → ℕ → ℂ
  | [], _, _ => 0
  | e :: L, i, j =>
    if e.1 then (match j with | 0 => 0 | j + 1 => contr L i j)
    else (match i with | 0 => vip e.2 ((cres L).getD j 0) | i + 1 => contr L i j)

/-- number of (annihilator, creator) pairs with the annihilator to the left -/
def Icnt : List (Ev N) → ℕ
  | [] => 0
  | e :: L => if e.1 then Icnt L else (cres L).length + Icnt L

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def sgnW (L : List (Ev N)) : ℂ := (-1) ^ (Icnt L + tri (cres L).length)

lemma prodOps_append (A B : List (Ev N)) (ψ : St N) :
    prodOps (A ++ B) ψ = prodOps A (prodOps B ψ) := by
  induction A with
  | nil => rfl
  | cons e A ih => simp only [List.cons_append, prodOps, Function.comp_apply, ih]

lemma annV_add (w : Fin N → ℂ) (f g : St N) : annV w (f + g) = annV w f + annV w g := by
  funext S; simp only [annV, anF, Pi.add_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma annV_smul (w : Fin N → ℂ) (c : ℂ) (f : St N) : annV w (c • f) = c • annV w f := by
  funext S; simp only [annV, anF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma annV_sum {ι : Type*} (w : Fin N → ℂ) (s : Finset ι) (f : ι → St N) :
    annV w (∑ i ∈ s, f i) = ∑ i ∈ s, annV w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext S; simp [annV, anF]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, annV_add, ih]

lemma ip_add (φ f g : St N) : ip φ (f + g) = ip φ f + ip φ g := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ip_smul (φ f : St N) (c : ℂ) : ip φ (c • f) = c * ip φ f := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_; ring

lemma ip_sum {ι : Type*} (φ : St N) (s : Finset ι) (f : ι → St N) :
    ip φ (∑ i ∈ s, f i) = ∑ i ∈ s, ip φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add, ih]

/-- all events of `A` are annihilators -/
def AllAnn (A : List (Ev N)) : Prop := ∀ e ∈ A, e.1 = false

lemma prodOps_allAnn (A : List (Ev N)) (hA : AllAnn A) (ψ : St N) :
    prodOps A ψ = (A.map (fun e => annV e.2)).foldr (· ∘ ·) id ψ := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    have he : e.1 = false := hA e (List.mem_cons_self ..)
    simp only [prodOps, Function.comp_apply, List.map_cons, List.foldr_cons, opE, he,
      Bool.false_eq_true, if_false]
    rw [ih (fun x hx => hA x (List.mem_cons_of_mem _ hx))]

/-- moving a creator to the left through a block of annihilators -/
lemma move_cre (A : List (Ev N)) (hA : AllAnn A) (v : Fin N → ℂ) (χ : St N) :
    prodOps A (creV v χ) = (∑ i ∈ Finset.range A.length,
      ((-1 : ℂ) ^ (A.length + 1 + i) * vip (A.getD i (false, 0)).2 v) •
        prodOps (A.eraseIdx i) χ) + ((-1 : ℂ) ^ A.length) • creV v (prodOps A χ) := by
  induction A with
  | nil => simp [prodOps]
  | cons e A ih =>
    have he : e.1 = false := hA e (List.mem_cons_self ..)
    have hA' : AllAnn A := fun x hx => hA x (List.mem_cons_of_mem _ hx)
    simp only [prodOps, Function.comp_apply, opE, he, Bool.false_eq_true, if_false]
    rw [ih hA', annV_add, annV_sum, annV_smul]
    have hcar : annV e.2 (creV v (prodOps A χ)) =
        vip e.2 v • prodOps A χ - creV v (annV e.2 (prodOps A χ)) := by
      funext S
      have := car_vec e.2 v (prodOps A χ) S
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    rw [hcar]
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.eraseIdx_cons_zero, List.getD_cons_succ, List.eraseIdx_cons_succ]
    simp only [prodOps, Function.comp_apply, opE, he, Bool.false_eq_true, if_false, annV_smul]
    funext S
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply]
    have hpow : ∀ i : ℕ, (-1 : ℂ) ^ (A.length + 1 + 1 + (i + 1)) = (-1) ^ (A.length + 1 + i) := by
      intro i
      rw [show A.length + 1 + 1 + (i + 1) = (A.length + 1 + i) + 2 by ring, pow_add]
      norm_num
    simp only [hpow]
    rw [show A.length + 1 + 1 + 0 = A.length + 2 by ring, pow_add, pow_succ]
    ring


lemma cres_append (A B : List (Ev N)) : cres (A ++ B) = cres A ++ cres B := by
  simp [cres, List.filterMap_append]

lemma anns_append (A B : List (Ev N)) : anns (A ++ B) = anns A ++ anns B := by
  simp [anns, List.filterMap_append]

lemma cres_cons (e : Ev N) (L : List (Ev N)) :
    cres (e :: L) = if e.1 then e.2 :: cres L else cres L := by
  unfold cres; rw [List.filterMap_cons]; split_ifs <;> simp_all

lemma anns_cons (e : Ev N) (L : List (Ev N)) :
    anns (e :: L) = if e.1 then anns L else e.2 :: anns L := by
  unfold anns; rw [List.filterMap_cons]; split_ifs <;> simp_all

lemma cres_allAnn (A : List (Ev N)) (hA : AllAnn A) : cres A = [] := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    rw [cres_cons, if_neg (by rw [hA e (List.mem_cons_self ..)]; decide)]
    exact ih (fun x hx => hA x (List.mem_cons_of_mem _ hx))

lemma anns_allAnn_length (A : List (Ev N)) (hA : AllAnn A) : (anns A).length = A.length := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    rw [anns_cons, if_neg (by rw [hA e (List.mem_cons_self ..)]; decide), List.length_cons,
      List.length_cons, ih (fun x hx => hA x (List.mem_cons_of_mem _ hx))]

lemma allAnn_eraseIdx (A : List (Ev N)) (hA : AllAnn A) (i : ℕ) : AllAnn (A.eraseIdx i) :=
  fun x hx => hA x ((List.eraseIdx_sublist A i).subset hx)

lemma contr_false (e : Ev N) (he : e.1 = false) (L : List (Ev N)) (i j : ℕ) :
    contr (e :: L) i j = (match i with | 0 => vip e.2 ((cres L).getD j 0) | i + 1 => contr L i j) := by
  simp [contr, he]

lemma contr_true (e : Ev N) (he : e.1 = true) (L : List (Ev N)) (i j : ℕ) :
    contr (e :: L) i j = (match j with | 0 => 0 | j + 1 => contr L i j) := by
  simp [contr, he]

lemma W1 (A : List (Ev N)) (hA : AllAnn A) (v : Fin N → ℂ) (L : List (Ev N)) (i : ℕ) :
    contr (A ++ (true, v) :: L) i 0 =
      if i < A.length then vip (A.getD i (false, 0)).2 v else 0 := by
  induction A generalizing i with
  | nil => simp [contr]
  | cons e A ih =>
    have he : e.1 = false := hA e (List.mem_cons_self ..)
    have hA' : AllAnn A := fun x hx => hA x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append, contr_false e he]
    rcases i with _ | i
    · simp only [List.length_cons, Nat.zero_lt_succ, if_true, List.getD_cons_zero]
      rw [cres_append, cres_allAnn A hA', List.nil_append, cres_cons]
      simp
    · simp only [ih hA', List.length_cons, List.getD_cons_succ]
      simp only [Nat.add_lt_add_iff_right]

lemma W2a (A : List (Ev N)) (hA : AllAnn A) (v : Fin N → ℂ) (L : List (Ev N)) (i j : ℕ) :
    contr (A ++ (true, v) :: L) i (j + 1) = contr (A ++ L) i j := by
  induction A generalizing i with
  | nil => simp [contr]
  | cons e A ih =>
    have he : e.1 = false := hA e (List.mem_cons_self ..)
    have hA' : AllAnn A := fun x hx => hA x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append, List.cons_append, contr_false e he, contr_false e he]
    rcases i with _ | i
    · simp only
      rw [cres_append, cres_allAnn A hA', List.nil_append, cres_cons, cres_append,
        cres_allAnn A hA', List.nil_append]
      simp
    · simp only [ih hA']

lemma W3 (A : List (Ev N)) (hA : AllAnn A) (L : List (Ev N)) (i : ℕ) (hi : i < A.length)
    (i' j : ℕ) :
    contr (A ++ L) (if i' < i then i' else i' + 1) j = contr (A.eraseIdx i ++ L) i' j := by
  induction A generalizing i i' with
  | nil => simp at hi
  | cons e A ih =>
    have he : e.1 = false := hA e (List.mem_cons_self ..)
    have hA' : AllAnn A := fun x hx => hA x (List.mem_cons_of_mem _ hx)
    rcases i with _ | k
    · simp only [Nat.not_lt_zero, if_false, List.eraseIdx_cons_zero, List.cons_append,
        contr_false e he]
    · rw [List.eraseIdx_cons_succ, List.cons_append, List.cons_append, contr_false e he,
        contr_false e he]
      rcases i' with _ | m
      · simp only [Nat.zero_lt_succ, if_true]
        rw [cres_append, cres_allAnn A hA', cres_append,
          cres_allAnn _ (allAnn_eraseIdx A hA' k)]
      · have hk : k < A.length := by simp at hi; omega
        have := ih hA' k hk m
        by_cases hmk : m < k
        · simp only [show m + 1 < k + 1 from by omega, if_true, hmk, if_true] at this ⊢
          exact this
        · simp only [show ¬ (m + 1 < k + 1) from by omega, if_false, hmk, if_false] at this ⊢
          exact this


lemma Icnt_allAnn_append (A B : List (Ev N)) (hA : AllAnn A) :
    Icnt (A ++ B) = A.length * (cres B).length + Icnt B := by
  induction A with
  | nil => simp [Icnt]
  | cons e A ih =>
    have he : e.1 = false := hA e (List.mem_cons_self ..)
    have hA' : AllAnn A := fun x hx => hA x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, Icnt, he, Bool.false_eq_true, if_false, ih hA', cres_append,
      cres_allAnn A hA', List.nil_append, List.length_cons]
    ring

lemma sgnW_step (A : List (Ev N)) (hA : AllAnn A) (v : Fin N → ℂ) (L : List (Ev N)) (i : ℕ)
    (hi : i < A.length) :
    sgnW (A ++ (true, v) :: L) = (-1) ^ (A.length + 1) * sgnW (A.eraseIdx i ++ L) := by
  unfold sgnW
  rw [Icnt_allAnn_append _ _ hA, Icnt_allAnn_append _ _ (allAnn_eraseIdx A hA i),
    cres_append, cres_append, cres_allAnn A hA, cres_allAnn _ (allAnn_eraseIdx A hA i),
    List.length_eraseIdx_of_lt hi]
  simp only [List.nil_append, cres_cons, if_true, List.length_cons, Icnt, tri]
  rw [← pow_add]
  obtain ⟨r, hr⟩ : ∃ r, A.length = r + 1 := ⟨A.length - 1, by omega⟩
  rw [hr]
  simp only [Nat.add_sub_cancel]
  have : (r + 1) * ((cres L).length + 1) + Icnt L + (tri (cres L).length + ((cres L).length + 1)) =
      (r + 1 + 1 + (r * (cres L).length + Icnt L + tri (cres L).length)) + 2 * (cres L).length := by
    ring
  rw [this, pow_add, pow_mul]
  norm_num

lemma exists_split (L : List (Ev N)) (h : ∃ e ∈ L, e.1 = true) :
    ∃ A v L', AllAnn A ∧ L = A ++ (true, v) :: L' := by
  induction L with
  | nil => simp at h
  | cons e L ih =>
    by_cases he : e.1 = true
    · exact ⟨[], e.2, L, fun x hx => by simp at hx, by
        obtain ⟨b, w⟩ := e; simp only at he; subst he; rfl⟩
    · have he' : e.1 = false := by simpa using he
      obtain ⟨x, hx, hx1⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hx1 he
      · obtain ⟨A, v, L', hA, rfl⟩ := ih ⟨x, hx, hx1⟩
        refine ⟨e :: A, v, L', ?_, rfl⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact he'
        · exact hA y hy

theorem wick : ∀ (k : ℕ) (L : List (Ev N)), L.length = k → ∀ n : ℕ, (cres L).length = n →
    (anns L).length = n → amp L = sgnW L * (Matrix.of fun i j : Fin n => contr L i j).det := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro L hk n hc ha
  by_cases hcre : ∃ e ∈ L, e.1 = true
  · obtain ⟨A, v, L', hA, rfl⟩ := exists_split L hcre
    set r := A.length with hr
    have hcL : (cres (A ++ (true, v) :: L')).length = (cres L').length + 1 := by
      rw [cres_append, cres_allAnn A hA, List.nil_append, cres_cons]; simp
    have haL : (anns (A ++ (true, v) :: L')).length = r + (anns L').length := by
      rw [anns_append, anns_cons, if_pos rfl, List.length_append, anns_allAnn_length A hA]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨(cres L').length, by omega⟩
    have hn' : (cres L').length = n' := by omega
    have hr_le : r ≤ n' + 1 := by omega
    -- amplitude expansion
    have hamp : amp (A ++ (true, v) :: L') = ∑ i ∈ Finset.range r,
        (-1 : ℂ) ^ (r + 1 + i) * vip (A.getD i (false, 0)).2 v * amp (A.eraseIdx i ++ L') := by
      unfold amp
      rw [prodOps_append]
      simp only [prodOps, Function.comp_apply, opE, if_true]
      rw [move_cre A hA, ip_add, ip_smul, ip_vac_creV, mul_zero, add_zero, ip_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ip_smul, prodOps_append]
    -- induction hypothesis for the contracted lists
    have hIH : ∀ i ∈ Finset.range r, amp (A.eraseIdx i ++ L') =
        sgnW (A.eraseIdx i ++ L') *
          (Matrix.of fun a b : Fin n' => contr (A.eraseIdx i ++ L') a b).det := by
      intro i hi
      have hi' : i < A.length := Finset.mem_range.mp hi
      refine IH _ ?_ _ rfl n' ?_ ?_
      · rw [← hk]; simp [List.length_eraseIdx_of_lt hi']; omega
      · rw [cres_append, cres_allAnn _ (allAnn_eraseIdx A hA i), List.nil_append, hn']
      · rw [anns_append, List.length_append, anns_allAnn_length _ (allAnn_eraseIdx A hA i),
          List.length_eraseIdx_of_lt hi']
        omega
    -- determinant expansion along the first column
    set M : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ :=
      Matrix.of fun i j : Fin (n' + 1) => contr (A ++ (true, v) :: L') i j with hM
    set g : ℕ → ℂ := fun i => if i < r then (-1 : ℂ) ^ i * vip (A.getD i (false, 0)).2 v *
      (Matrix.of fun a b : Fin n' => contr (A.eraseIdx i ++ L') a b).det else 0 with hg
    have hterm : ∀ i : Fin (n' + 1),
        (-1 : ℂ) ^ (i : ℕ) * M i 0 * (M.submatrix i.succAbove Fin.succ).det = g i := by
      intro i
      simp only [hM, hg, Matrix.of_apply, Fin.val_zero, W1 A hA v L']
      by_cases hi : (i : ℕ) < r
      · rw [if_pos hi, if_pos hi]
        congr 2
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
        rw [W2a A hA v L', ← W3 A hA L' i hi a b]
        congr 1
        simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
        split_ifs <;> simp_all
      · rw [if_neg hi, if_neg hi]; ring
    have hdet : M.det = ∑ i ∈ Finset.range r, (-1 : ℂ) ^ i * vip (A.getD i (false, 0)).2 v *
          (Matrix.of fun a b : Fin n' => contr (A.eraseIdx i ++ L') a b).det := by
      rw [Matrix.det_succ_column_zero, Finset.sum_congr rfl (fun i _ => hterm i),
        Fin.sum_univ_eq_sum_range g (n' + 1), ← Finset.sum_range_add_sum_Ico _ hr_le]
      rw [Finset.sum_eq_zero (s := Finset.Ico r (n' + 1)) (fun i hi => by
        simp only [hg]; rw [if_neg (by simp at hi; omega)]), add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hg]; rw [if_pos (Finset.mem_range.mp hi)]
    rw [hamp, hdet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hIH i hi, sgnW_step A hA v L' i (Finset.mem_range.mp hi), pow_add]
    ring
  · -- no creators: the list is empty
    have hall : AllAnn L := fun e he => by simpa using (not_exists.mp hcre e ∘ fun h => ⟨he, h⟩)
    have hc0 : n = 0 := by rw [← hc, cres_allAnn L hall]; rfl
    subst hc0
    have hL : L = [] := by
      rw [anns_allAnn_length L hall] at ha
      exact List.length_eq_zero_iff.mp ha
    subst hL
    simp [amp, prodOps, sgnW, Icnt, tri, cres, ip_self, nsq_vac]


/-! ### the norm bound for amplitudes -/

lemma nsq_opE_le (e : Ev N) (χ : St N) : nsq (opE e χ) ≤ vnsq e.2 * nsq χ := by
  unfold opE; split_ifs
  · exact nsq_creV_le _ _
  · exact nsq_annV_le _ _

lemma nsq_prodOps_le (L : List (Ev N)) (hL : ∀ e ∈ L, vnsq e.2 ≤ 1) (ψ : St N) :
    nsq (prodOps L ψ) ≤ nsq ψ := by
  induction L with
  | nil => simp [prodOps]
  | cons e L ih =>
    simp only [prodOps, Function.comp_apply]
    have h1 := nsq_opE_le e (prodOps L ψ)
    have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    have h3 := hL e (List.mem_cons_self ..)
    have h4 := nsq_nonneg (prodOps L ψ)
    nlinarith

lemma ip_norm_sq_le (φ ψ : St N) : ‖ip φ ψ‖ ^ 2 ≤ nsq φ * nsq ψ := by
  have h1 : ‖ip φ ψ‖ ≤ ∑ S, ‖φ S‖ * ‖ψ S‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp [ip]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => ‖φ S‖) (fun S => ‖ψ S‖)
  calc ‖ip φ ψ‖ ^ 2 ≤ (∑ S, ‖φ S‖ * ‖ψ S‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma amp_le_one (L : List (Ev N)) (hL : ∀ e ∈ L, vnsq e.2 ≤ 1) : ‖amp L‖ ≤ 1 := by
  have h1 := ip_norm_sq_le (vac (N := N)) (prodOps L vac)
  have h2 := nsq_prodOps_le L hL (vac (N := N))
  rw [nsq_vac] at h1 h2
  have h3 : ‖amp L‖ ^ 2 ≤ 1 := by unfold amp; nlinarith
  nlinarith [norm_nonneg (amp L)]

lemma sgnW_norm (L : List (Ev N)) : ‖sgnW L‖ = 1 := by
  simp [sgnW]

/-- the generalized Gram inequality for lists: the contraction matrix has determinant of
modulus at most one when all vectors have norm at most one -/
theorem det_contr_le (L : List (Ev N)) (hL : ∀ e ∈ L, vnsq e.2 ≤ 1) (n : ℕ)
    (hc : (cres L).length = n) (ha : (anns L).length = n) :
    ‖(Matrix.of fun i j : Fin n => contr L i j).det‖ ≤ 1 := by
  have h := wick L.length L rfl n hc ha
  have h2 := amp_le_one L hL
  rw [h, norm_mul, sgnW_norm, one_mul] at h2
  exact h2


/-! ### labelled events -/

section Labels

variable {m : ℕ} (F G : Fin m → Fin N → ℂ)

def dec : Fin m ⊕ Fin m → Ev N
  | Sum.inl k => (false, F k)
  | Sum.inr l => (true, G l)

def rowsOf (Ls : List (Fin m ⊕ Fin m)) : List (Fin m) := Ls.filterMap Sum.getLeft?

def colsOf (Ls : List (Fin m ⊕ Fin m)) : List (Fin m) := Ls.filterMap Sum.getRight?

lemma anns_map (Ls : List (Fin m ⊕ Fin m)) : anns (Ls.map (dec F G)) = (rowsOf Ls).map F := by
  induction Ls with
  | nil => rfl
  | cons x Ls ih =>
    rcases x with k | l
    · simp only [List.map_cons, dec, anns_cons, Bool.false_eq_true, if_false, ih, rowsOf,
        List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
    · simp only [List.map_cons, dec, anns_cons, if_true, ih, rowsOf, List.filterMap_cons,
        Sum.getLeft?_inr]

lemma cres_map (Ls : List (Fin m ⊕ Fin m)) : cres (Ls.map (dec F G)) = (colsOf Ls).map G := by
  induction Ls with
  | nil => rfl
  | cons x Ls ih =>
    rcases x with k | l
    · simp only [List.map_cons, dec, cres_cons, Bool.false_eq_true, if_false, ih, colsOf,
        List.filterMap_cons, Sum.getRight?_inl]
    · simp only [List.map_cons, dec, cres_cons, if_true, ih, colsOf, List.filterMap_cons,
        Sum.getRight?_inr, List.map_cons]

lemma mem_of_mem_rowsOf {Ls : List (Fin m ⊕ Fin m)} {k : Fin m} (h : k ∈ rowsOf Ls) :
    Sum.inl k ∈ Ls := by
  simp only [rowsOf, List.mem_filterMap] at h
  obtain ⟨x, hx, hx2⟩ := h
  rcases x with k' | l
  · simp only [Sum.getLeft?_inl, Option.some.injEq] at hx2; subst hx2; exact hx
  · simp at hx2

lemma mem_of_mem_colsOf {Ls : List (Fin m ⊕ Fin m)} {l : Fin m} (h : l ∈ colsOf Ls) :
    Sum.inr l ∈ Ls := by
  simp only [colsOf, List.mem_filterMap] at h
  obtain ⟨x, hx, hx2⟩ := h
  rcases x with k | l'
  · simp at hx2
  · simp only [Sum.getRight?_inr, Option.some.injEq] at hx2; subst hx2; exact hx

lemma pair_sublist_cons_iff {α : Type*} {a b x : α} {L : List α} (hax : a ≠ x) :
    List.Sublist [a, b] (x :: L) ↔ List.Sublist [a, b] L := by
  constructor
  · intro h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, _⟩
    · exact h
    · simp only [List.cons.injEq] at hr; exact absurd hr.1 hax
  · intro h; exact h.cons x

lemma contr_labels (Ls : List (Fin m ⊕ Fin m)) (hnd : Ls.Nodup) (i j : ℕ)
    (hi : i < (rowsOf Ls).length) (hj : j < (colsOf Ls).length) :
    contr (Ls.map (dec F G)) i j = vip (F (rowsOf Ls)[i]) (G (colsOf Ls)[j]) *
      (if List.Sublist [Sum.inl (rowsOf Ls)[i], Sum.inr (colsOf Ls)[j]] Ls then 1 else 0) := by
  induction Ls generalizing i j with
  | nil => simp [rowsOf] at hi
  | cons x Ls ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hx := (List.nodup_cons.mp hnd).1
    rcases x with k | l
    · have hr : rowsOf (Sum.inl k :: Ls) = k :: rowsOf Ls := by simp [rowsOf]
      have hc : colsOf (Sum.inl k :: Ls) = colsOf Ls := by
        simp [colsOf, List.filterMap_cons, Sum.getRight?_inl]
      simp only [hr, hc] at hi hj ⊢
      rw [List.map_cons, contr_false _ (by simp [dec])]
      rcases i with _ | i
      · simp only [List.getElem_cons_zero, dec]
        rw [cres_map, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
        rw [if_pos]
        · ring
        · exact List.cons_sublist_cons.mpr
            (List.singleton_sublist.mpr (mem_of_mem_colsOf (List.getElem_mem hj)))
      · simp only [List.getElem_cons_succ]
        rw [ih hnd' i j (by simpa using hi) hj]
        congr 2
        apply propext
        refine (pair_sublist_cons_iff ?_).symm
        intro h
        apply hx
        rw [← h]
        exact mem_of_mem_rowsOf (List.getElem_mem _)
    · have hr : rowsOf (Sum.inr l :: Ls) = rowsOf Ls := by
        simp [rowsOf, List.filterMap_cons, Sum.getLeft?_inr]
      have hc : colsOf (Sum.inr l :: Ls) = l :: colsOf Ls := by simp [colsOf]
      simp only [hr, hc] at hi hj ⊢
      rw [List.map_cons, contr_true _ (by simp [dec])]
      rcases j with _ | j
      · simp only [List.getElem_cons_zero]
        rw [if_neg, mul_zero]
        rw [pair_sublist_cons_iff (by simp)]
        intro h
        exact hx (h.subset (by simp))
      · simp only [List.getElem_cons_succ]
        rw [ih hnd' i j hi (by simpa using hj)]
        congr 2
        apply propext
        exact (pair_sublist_cons_iff (by simp)).symm

end Labels


/-! ### sorting the labels by key -/

section Keys

variable {m : ℕ} {α : Type*} [LinearOrder α] (κ κ' : Fin m → α)

def keyL : Fin m ⊕ Fin m → α := Sum.elim κ κ'

def allLabels (m : ℕ) : List (Fin m ⊕ Fin m) :=
  (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

lemma allLabels_nodup : (allLabels m).Nodup := by
  unfold allLabels
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange m).map Sum.inl_injective,
    (List.nodup_finRange m).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha hb
  obtain ⟨k, -, rfl⟩ := ha
  obtain ⟨l, -, rfl⟩ := hb
  simp

lemma mem_allLabels (x : Fin m ⊕ Fin m) : x ∈ allLabels m := by
  rcases x with k | l <;> simp [allLabels]

def sortedLabels : List (Fin m ⊕ Fin m) :=
  (allLabels m).mergeSort (fun a b => decide (keyL κ κ' b ≤ keyL κ κ' a))

lemma sorted_perm : (sortedLabels κ κ').Perm (allLabels m) := List.mergeSort_perm _ _

lemma sorted_nodup : (sortedLabels κ κ').Nodup := (sorted_perm κ κ').nodup_iff.mpr allLabels_nodup

lemma mem_sorted (x : Fin m ⊕ Fin m) : x ∈ sortedLabels κ κ' :=
  (sorted_perm κ κ').mem_iff.mpr (mem_allLabels x)

lemma sorted_pairwise : (sortedLabels κ κ').Pairwise
    (fun a b => decide (keyL κ κ' b ≤ keyL κ κ' a) = true) := by
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  · intro a b
    rcases le_total (keyL κ κ' a) (keyL κ κ' b) with h | h <;> simp [h]

lemma two_mem_sublist {β : Type*} {L : List β} {x y : β} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : x ≠ y) : List.Sublist [x, y] L ∨ List.Sublist [y, x] L := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    by_cases hzx : z = x
    · subst hzx
      have hy' : y ∈ L := by
        rcases List.mem_cons.mp hy with h | h
        · exact absurd h.symm hxy
        · exact h
      left; exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy')
    · by_cases hzy : z = y
      · subst hzy
        have hx' : x ∈ L := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h.symm hzx
          · exact h
        right; exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hx')
      · have hx' : x ∈ L := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
        have hy' : y ∈ L := (List.mem_cons.mp hy).resolve_left (Ne.symm hzy)
        rcases ih hx' hy' with h | h
        · left; exact h.cons z
        · right; exact h.cons z

lemma sublist_iff_key (hne : ∀ k l, κ k ≠ κ' l) (k l : Fin m) :
    List.Sublist [Sum.inl k, Sum.inr l] (sortedLabels κ κ') ↔ κ' l < κ k := by
  have hp := sorted_pairwise κ κ'
  constructor
  · intro h
    have := (hp.sublist h)
    rw [List.pairwise_pair] at this
    simp only [decide_eq_true_eq, keyL, Sum.elim_inl, Sum.elim_inr] at this
    exact lt_of_le_of_ne (of_decide_eq_true this) (fun h => hne k l h.symm)
  · intro hlt
    rcases two_mem_sublist (mem_sorted κ κ' (Sum.inl k)) (mem_sorted κ κ' (Sum.inr l))
      (by simp) with h | h
    · exact h
    · have := (hp.sublist h)
      rw [List.pairwise_pair] at this
      simp only [decide_eq_true_eq, keyL, Sum.elim_inl, Sum.elim_inr] at this
      exact absurd (of_decide_eq_true this) (not_le.mpr hlt)

lemma rowsOf_allLabels : rowsOf (allLabels m) = List.finRange m := by
  simp [rowsOf, allLabels, List.filterMap_append, List.filterMap_map, Function.comp_def]

lemma colsOf_allLabels : colsOf (allLabels m) = List.finRange m := by
  simp [colsOf, allLabels, List.filterMap_append, List.filterMap_map, Function.comp_def]

lemma rowsOf_sorted_perm : (rowsOf (sortedLabels κ κ')).Perm (List.finRange m) := by
  rw [← rowsOf_allLabels]; exact (sorted_perm κ κ').filterMap _

lemma colsOf_sorted_perm : (colsOf (sortedLabels κ κ')).Perm (List.finRange m) := by
  rw [← colsOf_allLabels]; exact (sorted_perm κ κ').filterMap _

end Keys


/-- **Generalized Gram inequality** (finite-dimensional form): for vectors of norm at most one,
`|det (⟨F_k, G_l⟩ 1[κ' l < κ k])| ≤ 1` whenever no row key equals a column key. -/
theorem GGk {m : ℕ} {α : Type*} [LinearOrder α] (F G : Fin m → Fin N → ℂ)
    (hF : ∀ k, vnsq (F k) ≤ 1) (hG : ∀ l, vnsq (G l) ≤ 1) (κ κ' : Fin m → α)
    (hne : ∀ k l, κ k ≠ κ' l) :
    ‖(Matrix.of fun k l => vip (F k) (G l) * if κ' l < κ k then 1 else 0).det‖ ≤ 1 := by
  set Ls := sortedLabels κ κ' with hLs
  set L := Ls.map (dec F G) with hLdef
  have hrl : (rowsOf Ls).length = m := by
    rw [(rowsOf_sorted_perm κ κ').length_eq, List.length_finRange]
  have hcl : (colsOf Ls).length = m := by
    rw [(colsOf_sorted_perm κ κ').length_eq, List.length_finRange]
  have hL : ∀ e ∈ L, vnsq e.2 ≤ 1 := by
    intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    rcases x with k | l
    · exact hF k
    · exact hG l
  have hc : (cres L).length = m := by rw [cres_map, List.length_map, hcl]
  have ha : (anns L).length = m := by rw [anns_map, List.length_map, hrl]
  have hdet := det_contr_le L hL m hc ha
  have hndr : (rowsOf Ls).Nodup :=
    (rowsOf_sorted_perm κ κ').nodup_iff.mpr (List.nodup_finRange m)
  have hndc : (colsOf Ls).Nodup :=
    (colsOf_sorted_perm κ κ').nodup_iff.mpr (List.nodup_finRange m)
  let σ : Fin m → Fin m := fun i => (rowsOf Ls)[(i : ℕ)]'(by rw [hrl]; exact i.isLt)
  let π : Fin m → Fin m := fun j => (colsOf Ls)[(j : ℕ)]'(by rw [hcl]; exact j.isLt)
  have hσ : Function.Bijective σ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hndr).mp hij), rfl⟩
  have hπ : Function.Bijective π := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hndc).mp hij), rfl⟩
  set M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun k l => vip (F k) (G l) * if κ' l < κ k then 1 else 0 with hM
  have hmat : (Matrix.of fun i j : Fin m => contr L i j) = M.submatrix σ π := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, hM, hLdef]
    rw [contr_labels F G Ls (sorted_nodup κ κ') i j (by rw [hrl]; exact i.isLt)
      (by rw [hcl]; exact j.isLt)]
    congr 2
    exact propext (sublist_iff_key κ κ' hne _ _)
  rw [hmat] at hdet
  have hsub : M.submatrix σ π =
      (M.submatrix (Equiv.ofBijective σ hσ) id).submatrix id (Equiv.ofBijective π hπ) := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute', Matrix.det_permute] at hdet
  have hs : ∀ s : ℤˣ, |((s : ℤ) : ℝ)| = 1 := fun s => by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  simpa [norm_mul, hs] using hdet

end GG

end

noncomputable section

namespace GG

/-- **Generalized Gram inequality** for an arbitrary complex inner product space. -/
theorem GGabs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ} {α : Type*}
    [LinearOrder α] (F G : Fin m → E) (hF : ∀ k, ‖F k‖ ≤ 1) (hG : ∀ l, ‖G l‖ ≤ 1)
    (κ κ' : Fin m → α) (hne : ∀ k l, κ k ≠ κ' l) :
    ‖(Matrix.of fun k l => inner ℂ (F k) (G l) * if κ' l < κ k then 1 else 0).det‖ ≤ 1 := by
  classical
  set K : Submodule ℂ E := Submodule.span ℂ (Set.range F ∪ Set.range G) with hK
  haveI : FiniteDimensional ℂ K :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range F).union (Set.finite_range G))
  set b := stdOrthonormalBasis ℂ K with hb
  have hFK : ∀ k, F k ∈ K := fun k => Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  have hGK : ∀ l, G l ∈ K := fun l => Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  let F' : Fin m → Fin (Module.finrank ℂ K) → ℂ := fun k i => b.repr ⟨F k, hFK k⟩ i
  let G' : Fin m → Fin (Module.finrank ℂ K) → ℂ := fun l i => b.repr ⟨G l, hGK l⟩ i
  have hip : ∀ k l, vip (F' k) (G' l) = inner ℂ (F k) (G l) := by
    intro k l
    have h1 : inner ℂ (b.repr ⟨F k, hFK k⟩) (b.repr ⟨G l, hGK l⟩) =
        inner ℂ (⟨F k, hFK k⟩ : K) ⟨G l, hGK l⟩ := b.repr.inner_map_map _ _
    rw [Submodule.coe_inner] at h1
    rw [← h1, PiLp.inner_apply]
    simp only [vip, F', G', RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnorm : ∀ (v : E) (hv : v ∈ K), vnsq (fun i => b.repr ⟨v, hv⟩ i) = ‖v‖ ^ 2 := by
    intro v hv
    have h1 : ‖b.repr ⟨v, hv⟩‖ = ‖v‖ := by rw [b.repr.norm_map]; rfl
    rw [← h1, PiLp.norm_sq_eq_of_L2]
    rfl
  have hF' : ∀ k, vnsq (F' k) ≤ 1 := by
    intro k
    rw [hnorm (F k) (hFK k)]
    have := hF k
    nlinarith [norm_nonneg (F k)]
  have hG' : ∀ l, vnsq (G' l) ≤ 1 := by
    intro l
    rw [hnorm (G l) (hGK l)]
    have := hG l
    nlinarith [norm_nonneg (G l)]
  have := GGk F' G' hF' hG' κ κ' hne
  simp_rw [hip] at this
  exact this

end GG

open CumulantFermion

lemma tensVec_norm_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s : ℕ}
    (φ : H) (u : EuclideanSpace ℝ (Fin s)) (hφ : ‖φ‖ ≤ 1) (hu : ‖u‖ = 1) :
    ‖tensVec φ u‖ ≤ 1 := by
  have h1 : ‖tensVec φ u‖ ^ 2 = ‖u‖ ^ 2 * ‖φ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tensVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, norm_smul,
      Complex.norm_real, mul_pow]
  rw [hu, one_pow, one_mul] at h1
  have h2 : ‖tensVec φ u‖ ^ 2 ≤ 1 := by rw [h1]; nlinarith [norm_nonneg φ]
  nlinarith [norm_nonneg (tensVec φ u)]

/-- **Lemma 3.5** (the determinant bound). For every `n ≥ 1`, modes `x_1..x_n, y_1..y_n ∈ Ω`, times
`τ_1..τ_n ∈ [0, β]` and unit vectors `u_1..u_n ∈ ℝ^n`, the matrix `G_{ij} = g_{τ_i−τ_j}(x_i, y_j) ⟨u_i, u_j⟩`
(complex; `g_0` at `τ_i = τ_j`) satisfies `|det G| ≤ 2^{2n}` (arXiv:2512.12010v2, Lemma 3.5, p. 20). -/
theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → Ω) (τ : Fin n → ℝ)
    (hτ : ∀ i, τ i ∈ Set.Icc 0 β) (u : Fin n → EuclideanSpace ℝ (Fin n)) (hu : ∀ i, ‖u i‖ = 1) :
    ‖(Matrix.of fun i j => green β h (τ i - τ j) (x i) (y j) * ((inner ℝ (u i) (u j) : ℝ) : ℂ)).det‖
      ≤ 2 ^ (2 * n) := by
  obtain ⟨H, i1, i2, i3, φn, φn', φp, φp', hn1, hn2, hp1, hp2, -, -, htens⟩ :=
    lemma_4_7 h hh β hβ
  -- the index set `X = Ω × [0, β] × S^{n-1}`
  let X := Ω × Set.Icc (0 : ℝ) β × {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1}
  let M1 : X → X → ℂ := fun z z' =>
    green β h ((z.2.1 : ℝ) - z'.2.1) z.1 z'.1 * (if (z.2.1 : ℝ) < z'.2.1 then 1 else 0) *
      ((inner ℝ (z.2.2 : EuclideanSpace ℝ (Fin n)) z'.2.2 : ℝ) : ℂ)
  let M2 : X → X → ℂ := fun z z' =>
    green β h ((z.2.1 : ℝ) - z'.2.1) z.1 z'.1 * (if (z'.2.1 : ℝ) ≤ z.2.1 then 1 else 0) *
      ((inner ℝ (z.2.2 : EuclideanSpace ℝ (Fin n)) z'.2.2 : ℝ) : ℂ)
  have hM1 : HasUniformDetBound M1 1 := by
    intro m xs ys
    rw [one_pow]
    have key := GG.GGabs (fun k => tensVec (φn ((xs k).1, (xs k).2.1)) ((xs k).2.2).1)
      (fun l => tensVec (φn' ((ys l).1, (ys l).2.1)) ((ys l).2.2).1)
      (fun k => tensVec_norm_le _ _ (hn1 _) (xs k).2.2.2)
      (fun l => tensVec_norm_le _ _ (hn2 _) (ys l).2.2.2)
      (fun k => toLex (-((xs k).2.1 : ℝ), (0 : ℕ)))
      (fun l => toLex (-((ys l).2.1 : ℝ), (1 : ℕ)))
      (fun k l h => by have := congrArg (fun p => (ofLex p).2) h; simp at this)
    convert key using 3
    ext k l
    simp only [Matrix.of_apply, M1]
    have ht := (htens n ((xs k).1, (xs k).2.1) ((ys l).1, (ys l).2.1) (xs k).2.2 (ys l).2.2
      (xs k).2.2.2 (ys l).2.2.2).1
    simp only at ht
    rw [ht]
    congr 1
    simp only [Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff, neg_inj]
    by_cases hlt : ((xs k).2.1 : ℝ) < (ys l).2.1
    · simp [hlt]
    · simp [hlt]
  have hM2 : HasUniformDetBound M2 1 := by
    intro m xs ys
    rw [one_pow]
    have key := GG.GGabs (fun k => tensVec (φp ((xs k).1, (xs k).2.1)) ((xs k).2.2).1)
      (fun l => tensVec (φp' ((ys l).1, (ys l).2.1)) ((ys l).2.2).1)
      (fun k => tensVec_norm_le _ _ (hp1 _) (xs k).2.2.2)
      (fun l => tensVec_norm_le _ _ (hp2 _) (ys l).2.2.2)
      (fun k => toLex (((xs k).2.1 : ℝ), (1 : ℕ)))
      (fun l => toLex (((ys l).2.1 : ℝ), (0 : ℕ)))
      (fun k l h => by have := congrArg (fun p => (ofLex p).2) h; simp at this)
    convert key using 3
    ext k l
    simp only [Matrix.of_apply, M2]
    have ht := (htens n ((xs k).1, (xs k).2.1) ((ys l).1, (ys l).2.1) (xs k).2.2 (ys l).2.2
      (xs k).2.2.2 (ys l).2.2.2).2
    simp only at ht
    rw [ht]
    congr 1
    simp only [Prod.Lex.toLex_lt_toLex]
    by_cases hle : ((ys l).2.1 : ℝ) ≤ (xs k).2.1
    · rw [if_pos hle, if_pos]
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by norm_num⟩
    · rw [if_neg hle, if_neg]
      rintro (h | ⟨h, _⟩)
      · exact hle h.le
      · exact hle h.le
  have hsum := lemma_4_5 M1 M2 1 1 zero_le_one zero_le_one hM1 hM2
  have hb := hsum n (fun i => (x i, ⟨τ i, hτ i⟩, ⟨u i, hu i⟩))
    (fun j => (y j, ⟨τ j, hτ j⟩, ⟨u j, hu j⟩))
  have heq : (Matrix.of fun k l => (fun z z' => M1 z z' + M2 z z')
      ((fun i => (x i, (⟨τ i, hτ i⟩ : Set.Icc (0 : ℝ) β),
        (⟨u i, hu i⟩ : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1}))) k)
      ((fun j => (y j, (⟨τ j, hτ j⟩ : Set.Icc (0 : ℝ) β),
        (⟨u j, hu j⟩ : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1}))) l)) =
      Matrix.of fun i j => green β h (τ i - τ j) (x i) (y j) * ((inner ℝ (u i) (u j) : ℝ) : ℂ) := by
    ext i j
    simp only [Matrix.of_apply, M1, M2]
    by_cases hlt : τ i < τ j
    · rw [if_pos hlt, if_neg (not_le.mpr hlt)]; ring
    · rw [if_neg hlt, if_pos (not_lt.mp hlt)]; ring
  rw [heq] at hb
  calc _ ≤ (1 + 1 : ℝ) ^ (2 * n) := hb
    _ = 2 ^ (2 * n) := by norm_num
