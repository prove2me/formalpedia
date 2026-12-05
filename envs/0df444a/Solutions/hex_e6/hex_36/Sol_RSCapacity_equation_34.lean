-- Prove2me | solution 1 for RSCapacity.equation_34
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:41:49.024858+00:00
-- url     : https://prove2.me/submissions/531598c2-dcce-4fe4-9508-06c945395eef

import Mathlib
import Definitions.hex_95.hex_0f.Def_RSCapacity_LocalConstraints

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Pointwise
open MvPolynomial
namespace RSCapacity

private def Bnd {σ F : Type*} [Field F] (w : σ → ℤ) (b : ℤ) (p : MvPolynomial σ F) : Prop :=
  ∀ e ∈ p.support, Finsupp.weight w e ≤ b

section Bounds
variable {σ F : Type*} [Field F] {w : σ → ℤ} {a b : ℤ} {p q : MvPolynomial σ F}

private theorem bmono (h : Bnd w a p) (hab : a ≤ b) : Bnd w b p := fun e he => (h e he).trans hab
private theorem bzero : Bnd w a (0 : MvPolynomial σ F) := by simp [Bnd]
private theorem bC (x : F) : Bnd w 0 (C x) := by
  classical
  intro e he
  by_cases h : x = 0
  · simp [h] at he
  · simp [support_C, h] at he
    simp [he]
private theorem bX (i : σ) : Bnd w (w i) (X i : MvPolynomial σ F) := by
  classical
  intro e he
  simp only [support_X, Finset.mem_singleton] at he
  simp [he, Finsupp.weight_single]
private theorem badd (hp : Bnd w a p) (hq : Bnd w a q) : Bnd w a (p + q) := by
  classical
  intro e he
  exact (Finset.mem_union.mp (support_add he)).elim (hp e) (hq e)
private theorem bmul (hp : Bnd w a p) (hq : Bnd w b q) : Bnd w (a + b) (p * q) := by
  classical
  intro e he
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q he)
  rw [map_add]
  exact add_le_add (hp _ hu) (hq _ hv)
private theorem bpow (hp : Bnd w a p) (k : ℕ) : Bnd w ((k : ℤ) * a) (p ^ k) := by
  induction k with
  | zero => simpa using (bC (w := w) (σ := σ) (1 : F))
  | succ k ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using bmul ih hp
private theorem bprod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) (u : ι → ℤ)
    (h : ∀ j, Bnd w (u j) (f j)) : Bnd w (∑ j ∈ s, u j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bC (w := w) (σ := σ) (1 : F))
  | insert j s hj ih => simpa [hj] using bmul (h j) ih
end Bounds

private def wt (n : ℕ) (z : ℤ) (t : Fin n → ℤ) : Fin (n+3) → ℤ :=
  Fin.cases (-1) (Fin.cases 0 (Fin.cases z t))

private theorem facts {F : Type*} [Field F] (n : ℕ) (α y : F) (z : ℤ) (t : Fin n → ℤ)
    (hj : ∀ j : Fin (n+1), wt n z t j.succ.succ ≤ (j.val : ℤ) + 1) :
    let w := wt n z t
    Bnd w 0 (localSubstMap (n+1) α y 0) ∧ Bnd w 0 (localSubstMap (n+1) α y 1) := by
  classical
  let w := wt n z t
  have hw0 : w 0 = -1 := rfl
  have hw1 : w 1 = 0 := rfl
  have h0 := bX (F := F) (w := w) (0 : Fin (n+3))
  have h1 := bX (F := F) (w := w) (1 : Fin (n+3))
  rw [hw0] at h0
  rw [hw1] at h1
  have term (j : Fin (n+1)) : Bnd w 0 ((-1 : MvPolynomial (Fin (n+3)) F) ^ (j.val+2) *
      X 0 ^ (j.val+1) * X j.succ.succ) := by
    have sign : Bnd w 0 (-1 : MvPolynomial (Fin (n+3)) F) := by simpa using bC (w := w) (-1 : F)
    apply bmono (bmul (bmul (bpow sign _) (bpow h0 _)) (bX _))
    have := hj j
    dsimp [w] at *
    push_cast
    omega
  constructor
  · change Bnd w 0 (C α + X 0)
    exact badd (bC _) (bmono h0 (by decide))
  · change Bnd w 0 ((C y + _) + X 0 * X 1)
    apply badd _ (bmono (bmul h0 h1) (by decide))
    apply badd (bC _)
    intro e he
    obtain ⟨j, _, hh⟩ := Finset.mem_biUnion.mp (support_sum he)
    exact term j e hh

private theorem onSpace {F : Type*} [Field F] (A K n m : ℕ) (c s : ℝ) (α y : F)
    (z : ℤ) (t : Fin n → ℤ) (d : ℤ)
    (hj : ∀ j : Fin (n+1), wt n z t j.succ.succ ≤ (j.val : ℤ) + 1)
    (hd : ∀ (k : ℕ) (v : Fin n → ℕ), k ≤ m → v ∈ tailSet (n+1) m c s →
      (k : ℤ) * z + ∑ i, (v i : ℤ) * t i ≤ d)
    (Q : MvPolynomial (Fin (n+3)) F) (hQ : Q ∈ interpSpace F A K (n+1) m c s) :
    Bnd (wt n z t) d (localSubst (n+1) α y Q) := by
  classical
  let w := wt n z t
  let L := localSubstMap (n+1) α y
  have ⟨hx, hy⟩ := facts n α y z t hj
  unfold interpSpace at hQ
  induction hQ using Submodule.span_induction with
  | mem q h =>
    obtain ⟨a,b,k,v,hv,hk,_,_,rfl⟩ := h
    have h2 : L 2 = X 2 := rfl
    have ht (i : Fin n) : L (tailIdx (n+1) i) = X (tailIdx (n+1) i) := by
      simp [L, localSubstMap, tailIdx]
    have hz : w 2 = z := rfl
    have hw (i : Fin n) : w (tailIdx (n+1) i) = t i := rfl
    have gp := bprod (w := w) Finset.univ (fun i : Fin n => (X (tailIdx (n+1) i) : MvPolynomial _ F) ^ v i)
      (fun i => (v i : ℤ) * t i) (fun i => by rw [← hw i]; exact bpow (bX _) _)
    have p2 := bpow (bX (w := w) (F := F) (2 : Fin (n+3))) k
    rw [hz] at p2
    have all := bmul (bmul (bmul (bpow hx a) (bpow hy b)) p2) gp
    simp only [mul_zero, zero_add] at all
    unfold interpMonomial
    simp only [map_mul, map_prod, map_pow, localSubst, bind₁_X_right]
    change Bnd w d (L 0 ^ a * L 1 ^ b * L 2 ^ k * ∏ i, L (tailIdx (n+1) i) ^ v i)
    simp_rw [h2, ht]
    exact bmono all (hd k v hk hv)
  | zero => simpa only [map_zero] using (bzero (w := w) (a := d) (F := F))
  | add p q _ _ hp hq => rw [map_add]; exact badd hp hq
  | smul a p _ hp =>
    rw [map_smul]
    exact fun e he => hp e (support_smul he)

private theorem weightForm (n : ℕ) (z : ℤ) (t : Fin n → ℤ) (e : Fin (n+3) →₀ ℕ) :
    Finsupp.weight (wt n z t) e = -(e 0 : ℤ) + (e 2 : ℤ)*z +
      ∑ i : Fin n, (e (tailIdx (n+1) i) : ℤ)*t i := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  change e 0 • (-1 : ℤ) + (e 1 • (0 : ℤ) + (e 2 • z + ∑ i : Fin n, e (tailIdx (n+1) i) • t i)) = _
  simp [nsmul_eq_mul, add_assoc]

private theorem bounds {F : Type*} [Field F] (A K n m : ℕ) (c s : ℝ) (α y : F)
    (Q : interpSpace F A K (n+1) m c s) (e : Fin (n+3) →₀ ℕ)
    (he : e ∈ (localSubst (n+1) α y Q.val).support) :
    e 2 ≤ m + e 0 ∧ omegaW (r := n+1) (fun i => e (tailIdx (n+1) i)) ≤ Wcut (n+1) m c + e 0 := by
  have h1 := onSpace A K n m c s α y 1 (fun _ => 0) (m : ℤ) (by
    intro j
    cases j using Fin.cases with
    | zero => change (1 : ℤ) ≤ 0+1; decide
    | succ i => change (0 : ℤ) ≤ ((i.val+1 : ℕ) : ℤ)+1; positivity) (by
    intro k v hk hv; simpa using (show (k : ℤ) ≤ m by exact_mod_cast hk)) Q.val Q.property e he
  have h2 := onSpace A K n m c s α y 0 (fun i => (i.val : ℤ)+1) (Wcut (n+1) m c : ℤ) (by
    intro j
    cases j using Fin.cases with
    | zero => change (0 : ℤ) ≤ 0+1; decide
    | succ i => change (i.val : ℤ)+1 ≤ ((i.val+1 : ℕ) : ℤ)+1; push_cast; omega) (by
    intro k v hk hv
    have hh : omegaW (r := n+1) v ≤ Wcut (n+1) m c := hv.1
    simp only [mul_zero, zero_add, mul_comm (v _ : ℤ)]
    exact_mod_cast hh) Q.val Q.property e he
  rw [weightForm] at h1 h2
  simp at h1 h2
  constructor
  · omega
  · unfold omegaW
    have h : (∑ i : Fin n, (e (tailIdx (n+1) i) : ℤ) * (i.val + 1)) ≤ (Wcut (n+1) m c : ℤ) + e 0 := by omega
    simp_rw [mul_comm (e _ : ℤ)] at h
    exact_mod_cast h

private theorem triangles (N : ℕ) : (∑ k : Fin N, (k.val + 1)) * 2 = N*(N+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k+1)]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private theorem count {F : Type*} [Field F] (A K n : ℕ) (c s : ℝ) (α y : F) :
    rankPhi F A K (n+1) ((n+1)^3) c s α y ≤
      ((((n+1)^8 + (n+1)^6) * Lambda (n+1) ((Wcut (n+1) ((n+1)^3) c + (n+1)^3 : ℕ) : ℝ) : ℕ) : Cardinal) := by
  classical
  let r := n+1
  let m := r^3
  let N := r^2
  let W := Wcut r m c
  let tails : Set (Fin n → ℕ) := {v | (omegaW (r := r) v : ℝ) ≤ ((W + m : ℕ) : ℝ)}
  have ft : tails.Finite := by
    apply (Set.Finite.pi' (fun _ : Fin n => Set.finite_le_nat (W+m))).subset
    intro v hv i
    have hs : (i.val + 1)*v i ≤ omegaW (r := r) v := Finset.single_le_sum (f := fun j : Fin n => (j.val+1)*v j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hv' : omegaW (r := r) v ≤ W+m := by exact_mod_cast (show (omegaW (r := r) v : ℝ) ≤ ((W+m : ℕ) : ℝ) from hv)
    exact le_trans (by nlinarith : v i ≤ (i.val+1)*v i) (hs.trans hv')
  letI : Fintype tails := ft.fintype
  let G := {e : LocIdx r m // e.val 2 < 2*m ∧ (fun i : Fin n => e.val (tailIdx r i)) ∈ tails}
  let P := (k : Fin N) × Fin (r*(k.val+1))
  let U := P × Fin (2*m) × tails
  have hm : m = r*N := by dsimp [m,N]; ring
  have key (e : LocIdx r m) : e.val 1 < N := by
    have hh := e.property
    change e.val 0 + r * e.val 1 < m at hh
    by_contra! hn
    have := Nat.mul_le_mul_left r hn
    omega
  let row (e : LocIdx r m) : Fin N := (⟨e.val 1, key e⟩ : Fin N).rev
  have limit (e : LocIdx r m) : e.val 0 < r*((row e).val+1) := by
    have hrow : (row e).val + 1 + e.val 1 = N := by
      change N - (e.val 1 + 1) + 1 + e.val 1 = N
      have := key e
      omega
    have he := e.property
    change e.val 0 + r*e.val 1 < m at he
    have hh := congrArg (fun u => r*u) hrow
    change r*((row e).val + 1 + e.val 1) = r*N at hh
    rw [Nat.mul_add] at hh
    omega
  let enc (e : G) : U := (⟨row e.val, ⟨e.val.val 0, limit e.val⟩⟩, ⟨e.val.val 2, e.property.1⟩,
    ⟨fun i => e.val.val (tailIdx r i), e.property.2⟩)
  have inj : Function.Injective enc := by
    intro x y h
    have h0 := congrArg (fun u : U => u.1.2.val) h
    have h1 := congrArg (fun u : U => u.1.1.rev.val) h
    have h2 := congrArg (fun u : U => u.2.1.val) h
    have ht := congrArg (fun u : U => u.2.2.val) h
    apply Subtype.ext; apply Subtype.ext; ext j
    change Fin (n+3) at j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => cases j using Fin.cases with
      | zero => simpa [enc,row] using h1
      | succ j => cases j using Fin.cases with
        | zero => exact h2
        | succ i => exact congrFun ht i
  letI : Fintype G := Fintype.ofInjective enc inj
  let L := Phi F A K r m c s α y
  let restrict : LinearMap.range L →ₗ[F] (G → F) :=
    LinearMap.pi fun e => (LinearMap.proj e.val).comp (LinearMap.range L).subtype
  have zeroOff (f : LinearMap.range L) (e : LocIdx r m) (hne : ¬ (e.val 2 < 2*m ∧ (fun i : Fin n => e.val (tailIdx r i)) ∈ tails)) : f.val e = 0 := by
    obtain ⟨q,hq⟩ := f.property
    rw [← hq]
    change (localSubst r α y q.val).coeff e.val = 0
    by_contra h
    obtain ⟨hc,hw⟩ := bounds A K n m c s α y q e.val (mem_support_iff.mpr h)
    have small : e.val 0 < m := by have he := e.property; change e.val 0 + r * e.val 1 < m at he; omega
    apply hne
    refine ⟨by omega, ?_⟩
    change (omegaW (r := r) _ : ℝ) ≤ ((W+m : ℕ) : ℝ)
    have : omegaW (r := r) (fun i => e.val (tailIdx r i)) ≤ W+m := hw.trans (Nat.add_le_add_left small.le W)
    exact_mod_cast this
  have hi : Function.Injective restrict := by
    intro f g h
    apply Subtype.ext; funext e
    by_cases he : e.val 2 < 2*m ∧ (fun i : Fin n => e.val (tailIdx r i)) ∈ tails
    · exact congrFun h (⟨e,he⟩ : G)
    · rw [zeroOff f e he, zeroOff g e he]
  have hcard : Fintype.card U = (r^8 + r^6) * Lambda r ((W+m : ℕ) : ℝ) := by
    have htri := triangles N
    have ht : Fintype.card tails = Lambda r ((W+m : ℕ) : ℝ) := Set.fintypeCard_eq_ncard _
    simp only [U,P,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,← Finset.mul_sum,ht]
    calc
      _ = r * ((∑ k : Fin N, (k.val+1)) * 2) * m * Lambda r ((W+m : ℕ) : ℝ) := by ring
      _ = _ := by rw [htri]; dsimp [N,m]; ring
  change Module.rank F (LinearMap.range L) ≤ _
  have hh := restrict.rank_le_of_injective hi
  rw [rank_fun'] at hh
  refine hh.trans ?_
  exact_mod_cast (Fintype.card_le_of_injective enc inj).trans_eq hcard

end RSCapacity
open RSCapacity

theorem solution {F : Type*} [Field F] (A K r : ℕ) (c s : ℝ) (hr : 1 ≤ r) (hrK : r < K)
    (hKA : K ≤ A) (hc : 1 < c) (hcs : c < s) (hsu : s < (A : ℝ) / ((K : ℝ) - 1)) (α y : F) :
    rankPhi F A K r (r ^ 3) c s α y ≤
        (((r ^ 8 + r ^ 6) * Lambda r ((Wcut r (r ^ 3) c + r ^ 3 : ℕ) : ℝ) : ℕ) : Cardinal) ∧
      (r ^ 8 + r ^ 6) * Lambda r ((Wcut r (r ^ 3) c + r ^ 3 : ℕ) : ℝ) ≤
        2 * r ^ 8 * Lambda r ((Wcut r (r ^ 3) c + r ^ 3 : ℕ) : ℝ) := by
  cases r with
  | zero => omega
  | succ n =>
    refine ⟨RSCapacity.count A K n c s α y, Nat.mul_le_mul_right _ ?_⟩
    have h : (n+1)^6 ≤ (n+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
