-- Prove2me | solution 1 for GMProbEnc.signed_output_tests
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:13:36.55576+00:00
-- url     : https://prove2.me/submissions/8db507eb-2d0a-49b9-be3a-2a3f2f234db4

import Theorems.hex_a3.hex_72.Thm_AMRangeAvoid_Characterization_Aux_polyTime_outlen
import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial
open GMProbEnc PPADSIS.SubexpSIS Finset
noncomputable section
namespace Tests
abbrev Str := List Bool
variable {n m : ℕ}

lemma encLen (x : Str) : (encStr x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp [encStr] at ih ⊢
    omega

lemma decLen (x : Str) : (decStr x).1.length ≤ x.length := by
  induction x using decStr.induct <;> simp [decStr]; omega

lemma polyMono (p : ℕ[X]) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma lawLen {ι : Type} {code : ι → List Bool} (A : LVAlg code) (ha : A.IsExpPoly) :
    ∃ p : ℕ[X], ∀ a, ∀ y ∈ (A.law a).support, y.length ≤ p.eval (code a).length := by
  obtain ⟨M,hM,hr⟩ := ha.1
  obtain ⟨p,hp⟩ := AMRangeAvoid.Characterization.Aux.polyTime_outlen (f := M) hM
  refine ⟨p.comp (2*X + 1 + A.trial.coins),?_⟩
  intro a y hy
  unfold LVAlg.law at hy
  split at hy
  · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    rw [PMF.support_filter] at hz
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz.2
    obtain ⟨u,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    have h := hp (encStr (code a) ++ List.ofFn u)
    rw [hr _ _ (by simp),List.length_append,encLen,List.length_ofFn] at h
    simp only [eval_comp,eval_add,eval_mul,eval_X,eval_ofNat,eval_one,List.length_tail]
    exact (Nat.sub_le _ _).trans h
  simp at hy
  simp [hy]

lemma advLen (P : PKC) (M : MsgGen) (hg : P.gen.IsExpPoly) (he : P.enc.IsExpPoly)
    (hm : M.IsMG) : ∃ L : ℕ[X], ∀ k, ∀ e ∈ (P.keyLaw k).support,
      ∀ m ∈ (M.law k).support, ∀ α ∈ (P.encLaw e m).support,
      (advInput e α).length ≤ L.eval k := by
  obtain ⟨p,hp⟩ := lawLen _ hg
  obtain ⟨q,hq⟩ := lawLen _ he
  refine ⟨(2*p+1) + (2*q.comp (2*p+1+M.len)+1),?_⟩
  intro k e he m hm' α hα
  have hkey : e.length ≤ p.eval k := by
    obtain ⟨ed,hed,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hed
    exact (decLen y).trans (by simpa [unary] using hp k y hy)
  have hc := hq (e,m) α hα
  have hci : α.length ≤ q.eval (2*p.eval k+1+M.len.eval k) := by
    apply hc.trans
    apply polyMono
    simp only [encPair,List.length_append,encLen,hm.2 k m hm']
    omega
  simp only [advInput,List.length_append,encLen,eval_comp,eval_add,eval_mul,eval_ofNat,eval_one]
  omega

def wire (C : Circuit n m) (x : Str) (j : ℕ) :=
  (wireValues (wires n x) C.gates).getD j false

lemma len (x : Fin n → Bool) (gs : List Gate) : (wireValues x gs).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wireValues]
  | append_singleton gs g ih =>
    rw [show wireValues x (gs ++ [g]) = wireValues x gs ++ [g.eval (wireValues x gs)] by
      simp [wireValues]]
    simp [ih,Nat.add_assoc]

lemma extend (C : Circuit n m) (g : Gate) (hg : ∀ i ∈ g.args, i < n+C.size) :
    ∃ D : Circuit n 1, D.size = C.size+1 ∧ D.out 0 = n+C.size ∧
      (∀ x j, j < n+C.size → wire D x j = wire C x j) ∧
      ∀ x, wire D x (n+C.size) = g.eval (wireValues (wires n x) C.gates) := by
  let D : Circuit n 1 := {
    gates := C.gates ++ [g]
    out := fun _ => n+C.size
    wf_out := by simp [Circuit.size]
    wf_gates := by
      intro j h
      rw [List.get_eq_getElem]
      by_cases hj : j < C.gates.length
      · rw [List.getElem_append_left hj]
        exact C.wf_gates j hj
      simp at h
      have : j = C.gates.length := by omega
      subst j
      simpa [Circuit.size] using hg }
  have hd (x : Str) : wireValues (wires n x) D.gates =
      wireValues (wires n x) C.gates ++ [g.eval (wireValues (wires n x) C.gates)] := by
    simp [wireValues,D]
  refine ⟨D,by simp [D,Circuit.size],rfl,?_,?_⟩
  · intro x j hj
    simp only [wire,hd,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [len]; exact hj)]
  intro x
  simp only [wire,hd,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [len]; exact le_rfl)]
  simp [len,Circuit.size]

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma combine (C : Circuit n 1) (i : ℕ) (hi : i < n+C.size) :
    ∃ D : Circuit n 1, D.size = C.size+4 ∧
      (∀ x j, j < n+C.size → wire D x j = wire C x j) ∧
      ∀ x, sg (D.bit x) = sg (wire C x i) * sg (C.bit x) := by
  let j := C.out 0
  let a := n+C.size
  have hj : j < a := C.wf_out 0
  obtain ⟨A,hA,_,pA,eA⟩ := extend C (.and i j) (by simp [Gate.args,hi,hj,a] at *)
  obtain ⟨B,hB,_,pB,eB⟩ := extend A (.or i j) (by simp [Gate.args]; unfold a at hj; omega)
  obtain ⟨N,hN,_,pN,eN⟩ := extend B (.not (n+A.size)) (by simp [Gate.args]; omega)
  obtain ⟨D,hD,o,pD,eD⟩ := extend N (.or a (n+B.size)) (by simp [Gate.args,a]; omega)
  refine ⟨D,by omega,?_,?_⟩
  · intro x l hl
    rw [pD x l (by omega),pN x l (by omega),pB x l (by omega),pA x l hl]
  intro x
  change sg (wire D x (D.out 0)) = sg (wire C x i) * sg (wire C x j)
  rw [o,eD]
  change sg (wire N x a || wire N x (n+B.size)) = _
  rw [eN,pN x a (by unfold a; omega),pB x a (by unfold a; omega)]
  change sg (wire A x (n+C.size) || !(wire B x (n+A.size))) = _
  rw [eA,eB]
  change sg ((wire C x i && wire C x j) || !(wire A x i || wire A x j)) = _
  rw [pA x i hi,pA x j hj]
  cases wire C x i <;> cases wire C x j <;> norm_num [sg]

def singleOut (C : Circuit n m) (i : ℕ) (hi : i < n+C.size) : Circuit n 1 :=
  ⟨C.gates,fun _ => i,C.wf_gates,fun _ => hi⟩

lemma parity (C : Circuit n m) (S : Finset ℕ) (hf : ∀ i ∈ S, i < n+C.size)
    (hne : S.Nonempty) :
    ∃ D : Circuit n 1, C.size ≤ D.size ∧ D.size ≤ C.size + 4*S.card ∧
      (∀ x j, j < n+C.size → wire D x j = wire C x j) ∧
      ∀ x, sg (D.bit x) = ∏ j ∈ S, sg (wire C x j) := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert i S hi ih =>
    have h := hf i (mem_insert_self _ _)
    by_cases hS : S.Nonempty
    · obtain ⟨A,ha,hb,hp,he⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj)) hS
      obtain ⟨D,hd,hold,hsg⟩ := combine A i (by omega)
      rw [card_insert_of_notMem hi]
      refine ⟨D,by omega,by omega,fun x j hj => (hold x j (by omega)).trans (hp x j hj),?_⟩
      intro x
      rw [hsg,hp x i h,he,prod_insert hi]
    rw [not_nonempty_iff_eq_empty.mp hS]
    refine ⟨singleOut C i h,le_rfl,Nat.le_add_right _ _,fun _ _ _ => rfl,?_⟩
    intro x
    rw [insert_empty_eq,prod_singleton]
    rfl

lemma test (C : Circuit n m) (S : Finset ℕ) (hf : ∀ i ∈ S, i < n+C.size) :
    ∃ T : LineTapper, T.2.size ≤ C.size + 4*S.card + 4 ∧
      ∀ x, sg (T.2.bit x) = ∏ j ∈ S, sg (wire C x j) := by
  by_cases hS : S.Nonempty
  · obtain ⟨D,_,h,_,he⟩ := parity C S hf hS
    exact ⟨⟨n,D⟩,h.trans (Nat.le_add_right _ _),he⟩
  let A : Circuit 1 1 := ⟨[],fun _ => 0,by simp,by simp⟩
  obtain ⟨D,hD,_,he⟩ := combine A 0 (by decide)
  refine ⟨⟨1,D⟩,?_,?_⟩
  · change D.size ≤ _
    rw [hD,show A.size = 0 by rfl]; omega
  intro x
  rw [not_nonempty_iff_eq_empty.mp hS,prod_empty]
  change sg (D.bit x) = 1
  rw [he,show wire A x 0 = A.bit x from rfl]
  cases A.bit x <;> norm_num [sg]

lemma pad (C : Circuit n m) (x : Str) (i : ℕ) (hi : i < n) (hx : x.length ≤ i) :
    wire C x i = false := by
  have h (gs : List Gate) : (wireValues (wires n x) gs)[i]? = none ∨
      (wireValues (wires n x) gs)[i]? = some false := by
    induction gs using List.reverseRecOn with
    | nil =>
      right
      simp [wireValues,hi,wires,List.getD_eq_getElem?_getD,List.getElem?_eq_none hx]
    | append_singleton gs g ih =>
      rw [show wireValues (wires n x) (gs ++ [g]) = wireValues (wires n x) gs ++
        [g.eval (wireValues (wires n x) gs)] by simp [wireValues],
        List.getElem?_append_left (by rw [len]; omega)]
      exact ih
  rw [wire,List.getD_eq_getElem?_getD]
  rcases h C.gates with h|h <;> simp [h]

def live (C : Circuit n m) (b : ℕ) :=
  (univ.image C.out).filter fun i => i < b ∨ n ≤ i

lemma count (C : Circuit n m) (b : ℕ) : (live C b).card ≤ b + C.size := by
  have h : live C b ⊆ range b ∪ Ico n (n+C.size) := by
    intro i hi
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact mem_union.mpr (h.imp mem_range.mpr fun hn => mem_Ico.mpr ⟨hn,C.wf_out j⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (by simp))

lemma same (C : Circuit n m) (b : ℕ) (x y : Str) (hx : x.length ≤ b) (hy : y.length ≤ b) :
    C.evalStr x = C.evalStr y ↔ ∀ i ∈ live C b, wire C x i = wire C y i := by
  constructor
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact congrFun (List.ofFn_injective h) j
  intro h
  apply congrArg List.ofFn
  funext j
  change wire C x (C.out j) = wire C y (C.out j)
  by_cases hc : C.out j < b ∨ n ≤ C.out j
  · exact h _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j),hc⟩)
  rw [pad C x _ (by omega) (by omega),pad C y _ (by omega) (by omega)]

def chi (C : Circuit n m) (x : Str) (S : Finset ℕ) :=
  ∏ j ∈ S, sg (wire C x j)

lemma orth (C : Circuit n m) (x y : Str) (b : ℕ) (hx : x.length ≤ b) (hy : y.length ≤ b) :
    (∑ S ∈ (live C b).powerset, chi C y S * chi C x S) =
    if C.evalStr x = C.evalStr y then (2:ℝ)^(live C b).card else 0 := by
  simp only [chi,← prod_mul_distrib]
  rw [← prod_one_add]
  split
  next h =>
    have hh := (same C b x y hx hy).mp h
    rw [← Finset.prod_const]
    apply prod_congr rfl
    intro i hi
    rw [hh i hi]
    cases wire C y i <;> norm_num [sg]
  next h =>
    rw [same C b x y hx hy] at h
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    apply prod_eq_zero hi
    revert hne
    cases wire C x i <;> cases wire C y i <;> norm_num [sg]

open Classical in
def coef (C : Circuit n m) (b : ℕ) (v : Str) (S : Finset ℕ) : ℝ :=
  if h : ∃ y : Str, y.length ≤ b ∧ C.evalStr y = v then chi C h.choose S else 0

lemma coefBound (C : Circuit n m) (b : ℕ) (v : Str) (S : Finset ℕ) :
    |coef C b v S| ≤ 1 := by
  unfold coef
  split
  next h =>
    unfold chi
    rw [Finset.abs_prod]
    have e (z : Bool) : |sg z| = 1 := by cases z <;> norm_num [sg]
    simp [e]
  simp

lemma identity (C : Circuit n m) (b : ℕ) (x v : Str) (hx : x.length ≤ b) :
    (∑ S ∈ (live C b).powerset, coef C b v S * chi C x S) =
    if C.evalStr x = v then (2:ℝ)^(live C b).card else 0 := by
  classical
  by_cases h : ∃ y : Str, y.length ≤ b ∧ C.evalStr y = v
  · simp only [coef,dif_pos h]
    rw [orth C x h.choose b hx h.choose_spec.1,h.choose_spec.2]
  have hn : C.evalStr x ≠ v := fun he => h ⟨x,hx,he⟩
  simp [coef,h,hn]
end Tests
open Tests
open Classical in
theorem solution (Pk : PKC) (MG : MsgGen)
    (hg : Pk.gen.IsExpPoly) (he : Pk.enc.IsExpPoly) (hm : MG.IsMG) (R : ℕ[X]) :
    ∃ B : ℕ[X], ∀ k : ℕ, ∀ C : AnyCircuit, C.size ≤ R.eval k →
      ∃ (r : ℕ) (T : Fin r → LineTapper) (w : Fin r → ℝ)
        (s : List Bool → Fin r → ℝ),
        (∀ i, (T i).2.size ≤ B.eval k) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ v i, |s v i| ≤ 1) ∧
        ∀ e ∈ (Pk.keyLaw k).support, ∀ m ∈ (MG.law k).support,
          ∀ α ∈ (Pk.encLaw e m).support, ∀ v : List Bool,
          (if C.2.2.evalStr (advInput e α) = v then (1:ℝ) else 0) =
            ∑ i, w i * (s v i * (if (T i).2.bit (advInput e α) = true then 1 else -1)) := by
  obtain ⟨L,hL⟩ := advLen Pk MG hg he hm
  refine ⟨R + 4*(L+R) + 4,?_⟩
  intro k C hC
  rcases C with ⟨n,m,C⟩
  change C.size ≤ R.eval k at hC
  let b := L.eval k
  let S := live C b
  let r := Fintype.card ↥(S.powerset)
  let f : Fin r ≃ ↥(S.powerset) := (Fintype.equivFin _).symm
  have hf (i : Fin r) : (f i).val ⊆ S := mem_powerset.mp (f i).property
  have good (i : Fin r) : ∀ j ∈ (f i).val, j < n+C.size := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp (hf i hj)).1
    exact C.wf_out a
  choose T ht heq using fun i => Tests.test C (f i).val (good i)
  refine ⟨r,T,fun _ => ((2:ℝ)^S.card)⁻¹,fun v i => coef C b v (f i).val,
    ?_,fun _ => by positivity,?_,fun v i => coefBound _ _ _ _,?_⟩
  · intro i
    have h := (card_le_card (hf i)).trans (count C b)
    dsimp only [b] at h
    simp only [eval_add,eval_mul,eval_ofNat]
    exact (ht i).trans (by omega)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,r,Fintype.card_coe,
      card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  intro e hkey u hu α hα v
  let x := advInput e α
  have hx : x.length ≤ b := hL k e hkey u hu α hα
  change (if C.evalStr x = v then (1:ℝ) else 0) =
    ∑ i, ((2:ℝ)^S.card)⁻¹ * (coef C b v (f i).val * sg ((T i).2.bit x))
  have htest (i : Fin r) : sg ((T i).2.bit x) = chi C x (f i).val := heq i x
  simp only [htest,← Finset.mul_sum]
  rw [Equiv.sum_comp f (fun t => coef C b v t.val * chi C x t.val),
    Finset.sum_coe_sort S.powerset (fun t => coef C b v t * chi C x t)]
  unfold S
  rw [Tests.identity C b x v hx]
  split <;> simp

end
