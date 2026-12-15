-- Prove2me | solution 1 for AbelianCayleyHDX.maximal_minors_linearIndependent_of_oneGeneric
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T20:03:08.781736+00:00
-- url     : https://prove2.me/submissions/bde5b99e-ddc8-4598-b010-9c07de9bee25

import Mathlib

/- Maximal minors of a 1-generic matrix. Statement by Shuze Chen on Prove2Me.
   D. Eisenbud, The Geometry of Syzygies, Theorem 6.4 and Corollary A2.61.
   Used in S. Mao, arXiv:2609.08937, Proposition 4.6.
   Proof by Alexander Richard Towell (queelius) with Shannon (OpenAI Codex,
   GPT-6) and Codex subagents. We use an elementary eigenvalue argument
   on successive images of polynomial Koszul contractions. Compare the
   rank-variety method of Benson, Erdmann and Holloway, JPAA 211 (2007),
   proof of Theorem 2.6, for a related use of an eigenvalue on a quotient. -/

noncomputable section

/- 1-generic maximal minors, pencil descent.  The operator on the common
   cycles modulo A(ker B) is induced by the relation Ax ↦ Bx. -/
namespace ACH

variable {K : Type*} [Field K] [IsAlgClosed K]
variable {X Y Z : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

private theorem pencil (F G : X →ₗ[K] Y) [Module.Finite K X]
    (hf : Function.Surjective F) (hker : ∀ x, F x = 0 → G x = 0)
    (hs : ∀ c : K, Function.Surjective (G - c • F)) (y : Y) : y = 0 := by
  classical
  let : Module.Finite K Y := Module.Finite.of_surjective F hf
  obtain ⟨s, h⟩ := LinearMap.exists_rightInverse_of_surjective F (LinearMap.range_eq_top.mpr hf)
  let T : Module.End K Y := G.comp s
  have hT (x : X) : T (F x) = G x := by
    apply sub_eq_zero.mp
    change G (s (F x)) - G x = 0
    rw [← map_sub]
    apply hker
    rw [map_sub, ← LinearMap.comp_apply, h, LinearMap.id_apply, sub_self]
  by_contra hy
  let : Nontrivial Y := ⟨y, 0, hy⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  have hit : Function.Surjective (T - c • LinearMap.id : Y →ₗ[K] Y) := by
    intro z
    obtain ⟨x, hx⟩ := hs c z
    refine ⟨F x, ?_⟩
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hT] using hx
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  apply hv.2
  apply (LinearMap.injective_iff_surjective.mpr hit)
  rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Module.End.mem_eigenspace_iff.mp hv.1, sub_self]

/-- Exactness for a two-parameter pencil descends to the common cycles. -/
theorem descend (A B : X →ₗ[K] Y) (a b : Y →ₗ[K] Z)
    (U : Submodule K X) (V : Submodule K Y) (hfin : Module.Finite K ↥U)
    (hA : ∀ x ∈ U, A x ∈ V) (hB : ∀ x ∈ U, B x ∈ V)
    (haa : ∀ x ∈ U, a (A x) = 0) (hbb : ∀ x ∈ U, b (B x) = 0)
    (hab : ∀ x ∈ U, a (B x) = - b (A x))
    (ea : ∀ y ∈ V, a y = 0 → ∃ x ∈ U, A x = y)
    (epencil : ∀ c : K, ∀ y ∈ V, b y - c • a y = 0 → ∃ x ∈ U, B x - c • A x = y)
    (hker : ∀ x ∈ U, A x = 0 → ∃ z ∈ U, B z = 0 ∧ A z = B x) :
    ∀ y ∈ V, a y = 0 → b y = 0 → ∃ x ∈ U, B x = 0 ∧ A x = y := by
  let D := U ⊓ LinearMap.ker (a.comp B)
  let P := V ⊓ LinearMap.ker a ⊓ LinearMap.ker b
  let Q := ((U ⊓ LinearMap.ker B).map A).comap P.subtype
  have d_le : D ≤ U := inf_le_left
  let : Module.Finite K ↥D := Module.Finite.of_injective
    (Submodule.inclusion d_le) (Submodule.inclusion_injective d_le)
  let f : D →ₗ[K] P := (A.comp D.subtype).codRestrict P fun x => by
    have h : a (B x) = 0 := x.property.2
    rw [hab x x.property.1, neg_eq_zero] at h
    exact ⟨⟨hA x x.property.1, haa x x.property.1⟩, h⟩
  let g : D →ₗ[K] P := (B.comp D.subtype).codRestrict P fun x =>
    ⟨⟨hB x x.property.1, x.property.2⟩, hbb x x.property.1⟩
  let F := Q.mkQ.comp f
  let G := Q.mkQ.comp g
  have hf : Function.Surjective F := by
    intro w
    obtain ⟨y, rfl⟩ := Q.mkQ_surjective w
    obtain ⟨x, hx, eq⟩ := ea y y.property.1.1 y.property.1.2
    have h : a (B x) = 0 := by
      rw [hab x hx, eq, neg_eq_zero]
      exact y.property.2
    exact ⟨⟨x, hx, h⟩, congrArg Q.mkQ (Subtype.ext eq)⟩
  have hk : ∀ x, F x = 0 → G x = 0 := by
    intro x h
    change Q.mkQ (f x) = 0 at h
    change Q.mkQ (g x) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at h ⊢
    obtain ⟨z, ⟨hz, hbz⟩, eq⟩ := h
    change A z = A x at eq
    change B z = 0 at hbz
    obtain ⟨w, hw, hbw, he⟩ := hker (x - z) (U.sub_mem x.property.1 hz)
      (by rw [map_sub, eq, sub_self])
    rw [map_sub, hbz, sub_zero] at he
    exact ⟨w, ⟨hw, hbw⟩, he⟩
  have hs : ∀ c : K, Function.Surjective (G - c • F) := by
    intro c w
    obtain ⟨y, rfl⟩ := Q.mkQ_surjective w
    have ha : a y = 0 := y.property.1.2
    have hb : b y = 0 := y.property.2
    obtain ⟨x, hx, eq⟩ := epencil c y y.property.1.1 (by rw [ha, hb, smul_zero, sub_zero])
    have h : a (B x) = 0 := by
      rw [← eq, map_sub, map_smul, haa x hx, smul_zero, sub_zero] at ha
      exact ha
    let v : D := ⟨x, hx, h⟩
    refine ⟨v, ?_⟩
    change Q.mkQ (g v) - c • Q.mkQ (f v) = Q.mkQ y
    rw [← map_smul, ← map_sub]
    exact congrArg Q.mkQ (Subtype.ext eq)
  intro y hy ha hb
  let z : P := ⟨y, ⟨hy, ha⟩, hb⟩
  have hz := pencil F G hf hk hs (Q.mkQ z)
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hz
  obtain ⟨x, ⟨hx, hbx⟩, eq⟩ := hz
  exact ⟨x, hx, hbx, eq⟩

end ACH

namespace ACH

universe u v
variable {K : Type u} [Field K] {V : ℕ → Type v}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

/-- Successively contract along rows in their given order. -/
def contract : {k : ℕ} → ((Fin k → K) → ∀ n, V (n+1) →ₗ[K] V n) → V k → V 0
  | 0, _, f => f
  | k+1, D, f =>
    contract (k := k) (fun a n => D (Fin.cons 0 a) n) (D (Pi.single 0 1) k f)

theorem contract_zero (D : (Fin 0 → K) → ∀ n, V (n+1) →ₗ[K] V n) (f : V 0) :
    contract D f = f := rfl

theorem contract_succ {k : ℕ} (D : (Fin (k+1) → K) → ∀ n, V (n+1) →ₗ[K] V n)
    (f : V (k+1)) :
    contract D f =
      contract (k := k) (fun a n => D (Fin.cons 0 a) n) (D (Pi.single 0 1) k f) := rfl

variable [IsAlgClosed K]

private theorem common_lift {k : ℕ}
    (C : ∀ n, Submodule K (V n)) (D : (Fin k → K) → ∀ n, V (n+1) →ₗ[K] V n)
    (hfin : ∀ n, Module.Finite K ↥(C n))
    (hmap : ∀ a n x, x ∈ C (n+1) → D a n x ∈ C n)
    (hsquare : ∀ a n x, D a n (D a (n+1) x) = 0)
    (hanti : ∀ a b n x, D a n (D b (n+1) x) = - D b n (D a (n+1) x))
    (hlin : ∀ a b (c : K) n x, D (b - c • a) n x = D b n x - c • D a n x)
    (hExact : ∀ a, a ≠ 0 → ∀ n y, y ∈ C (n+1) → D a n y = 0 →
      ∃ x ∈ C (n+2), D a (n+1) x = y)
    (a b : Fin k → K) (ha : a ≠ 0) (hind : ∀ c : K, b - c • a ≠ 0)
    (n : ℕ) (y : V (n+1)) (hy : y ∈ (C (n+2)).map (D a (n+1))) (hby : D b n y = 0) :
    ∃ z ∈ C (n+2), D b (n+1) z = 0 ∧ D a (n+1) z = y := by
  obtain ⟨w, hw, rfl⟩ := hy
  refine descend (D a (n+1)) (D b (n+1)) (D a n) (D b n) (C (n+2)) (C (n+1))
    (hfin _) (hmap a _) (hmap b _) (fun x _ => hsquare a n x) (fun x _ => hsquare b n x)
    (fun x _ => hanti a b n x) (hExact a ha n) ?_ ?_
    _ (hmap a _ _ hw) (hsquare a n w) hby
  · intro c y hy h
    rw [← hlin] at h
    obtain ⟨x, hx, eq⟩ := hExact _ (hind c) n y hy h
    exact ⟨x, hx, (hlin a b c (n+1) x).symm.trans eq⟩
  · intro x hx h
    obtain ⟨t, ht, rfl⟩ := hExact a ha (n+1) x hx h
    refine ⟨-D b (n+2) t, (C _).neg_mem (hmap b _ _ ht), ?_, ?_⟩
    · rw [map_neg, hsquare, neg_zero]
    · rw [map_neg, hanti, neg_neg]

/-- Restriction to the image of the first contraction retains the hypotheses
for all the remaining rows, with the top degree reduced by one. -/
theorem contract_eq_zero {k : ℕ}
    (C : ∀ n, Submodule K (V n)) (D : (Fin k → K) → ∀ n, V (n+1) →ₗ[K] V n)
    (hfin : ∀ n, Module.Finite K ↥(C n))
    (hmap : ∀ a n x, x ∈ C (n+1) → D a n x ∈ C n)
    (hsquare : ∀ a n x, D a n (D a (n+1) x) = 0)
    (hanti : ∀ a b n x, D a n (D b (n+1) x) = - D b n (D a (n+1) x))
    (hlin : ∀ a b (c : K) n x, D (b - c • a) n x = D b n x - c • D a n x)
    (hExact : ∀ a, a ≠ 0 → ∀ n y, y ∈ C (n+1) → D a n y = 0 →
      ∃ x ∈ C (n+2), D a (n+1) x = y)
    (htop : ∀ a, a ≠ 0 → ∀ n, k ≤ n+1 → ∀ y ∈ C (n+1), D a n y = 0 → y = 0)
    (f : V k) (hf : f ∈ C k) (h : contract D f = 0) : f = 0 := by
  induction k generalizing C with
  | zero => exact h
  | succ k ih =>
    let e : Fin (k+1) → K := Pi.single 0 1
    let t : (Fin k → K) → Fin (k+1) → K := fun a => Fin.cons 0 a
    have he : e ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [e] at this
    have ht (a : Fin k → K) (ha : a ≠ 0) (c : K) : t a - c • e ≠ 0 := by
      intro h0
      apply ha
      funext i
      have hi := congrFun h0 i.succ
      simpa [t, e] using hi
    have ht0 (a : Fin k → K) (ha : a ≠ 0) : t a ≠ 0 := by
      simpa using ht a ha 0
    let C' := fun n => (C (n+1)).map (D e n)
    let D' := fun a n => D (t a) n
    have fin' (n : ℕ) : Module.Finite K ↥(C' n) := by
      let : Module.Finite K ↥(C (n+1)) := hfin (n+1)
      let u : C (n+1) →ₗ[K] C' n := ((D e n).comp (C (n+1)).subtype).codRestrict
        (C' n) fun x => ⟨x, x.property, rfl⟩
      apply Module.Finite.of_surjective u
      intro y
      obtain ⟨x, hx, eq⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext eq⟩
    have lift' (a : Fin k → K) (ha : a ≠ 0) :=
      common_lift C D hfin hmap hsquare hanti hlin hExact e (t a) he (ht a ha)
    apply htop e he k le_rfl f hf
    refine ih C' D' fin' ?_ (fun a => hsquare (t a)) (fun a b => hanti (t a) (t b))
      ?_ ?_ ?_ (D e k f) ⟨f, hf, rfl⟩ h
    · intro a n y hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨-D (t a) (n+1) x, (C _).neg_mem (hmap _ _ _ hx), ?_⟩
      dsimp only [D']
      rw [map_neg, hanti, neg_neg]
    · intro a b c n x
      have teq : t (b - c • a) = t b - c • t a := by
        funext i
        cases i using Fin.cases <;> simp [t]
      dsimp only [D']
      rw [teq, hlin]
    · intro a ha n y hy h0
      obtain ⟨z, hz, htz, eq⟩ := lift' a ha n y hy h0
      obtain ⟨u, hu, hu'⟩ := hExact (t a) (ht0 a ha) (n+1) z hz htz
      refine ⟨D e (n+2) (-u), ⟨-u, (C _).neg_mem hu, rfl⟩, ?_⟩
      dsimp only [D']
      rw [hanti, map_neg, hu', map_neg, neg_neg, eq]
    · intro a ha n hn y hy h0
      obtain ⟨z, hz, htz, eq⟩ := lift' a ha n y hy h0
      have ez := htop (t a) (ht0 a ha) (n+1) (Nat.succ_le_succ hn) z hz htz
      rw [← eq, ez, map_zero]

end ACH

namespace ACH

abbrev Alt (K : Type*) [Field K] (m n : ℕ) := AlternatingMap K (Fin m → K) K (Fin n)

variable {K : Type*} [Field K] {m n : ℕ}

/-- Exterior multiplication by a covector, with no factorial denominators. -/
def wedge (l : (Fin m → K) →ₗ[K] K) (f : Alt K m n) : Alt K m (n+1) :=
  AlternatingMap.alternatizeUncurryFin (l.smulRight f)

lemma wedge_apply (l : (Fin m → K) →ₗ[K] K) (f : Alt K m n) (w : Fin (n+1) → Fin m → K) :
    wedge l f w = ∑ i : Fin (n+1), ((-1 : K) ^ i.val * l (w i)) * f (i.removeNth w) := by
  rw [wedge, AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [LinearMap.smulRight_apply, zsmul_eq_mul, mul_assoc]

private lemma remove_after_head {V : Type*} (v : V) (w : Fin (n+1) → V) (i : Fin (n+1)) :
    i.succ.removeNth (Matrix.vecCons v w) = Matrix.vecCons v (i.removeNth w) :=
  Fin.cons_comp_succ_succAbove v w i

/-- Contraction of the leading slot contributes the scalar. All
remaining slots cancel against the expansion after contraction. -/
theorem homotopy (l : (Fin m → K) →ₗ[K] K) (f : Alt K m (n+1)) (v : Fin m → K) :
    (wedge l f).curryLeft v + wedge l (f.curryLeft v) = (l v) • f := by
  ext w
  rw [AlternatingMap.add_apply, AlternatingMap.curryLeft_apply_apply, wedge_apply,
    wedge_apply, AlternatingMap.smul_apply, Fin.sum_univ_succ]
  have hzero : (0 : Fin (n+2)).removeNth (Matrix.vecCons v w) = w := by
    funext i
    simp [Fin.removeNth_apply]
  simp only [hzero, Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero,
    Fin.val_succ, Matrix.cons_val_succ, remove_after_head, AlternatingMap.curryLeft_apply_apply,
    smul_eq_mul, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  abel

/-- Wedge with a fixed covector, packaged as a linear map. -/
def wedgeL (l : (Fin m → K) →ₗ[K] K) : Alt K m n →ₗ[K] Alt K m (n+1) where
  toFun := wedge l
  map_add' f g := by
    ext w
    simp only [wedge_apply, AlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext w
    simp only [wedge_apply, AlternatingMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] theorem wedgeL_apply (l : (Fin m → K) →ₗ[K] K) (f : Alt K m n) :
    wedgeL l f = wedge l f := rfl

end ACH

/- Scalar polynomial ingredient: composition with a linear map preserves degree.
   Division by the displacement after a rank-one substitution saves one degree. -/
namespace ACH
open MvPolynomial
variable {K : Type*} [Field K] {t : ℕ}

def Bound (d : ℕ) (f : (Fin t → K) → K) : Prop :=
  ∃ p : MvPolynomial (Fin t) K, p.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x p = f x

theorem bound_linear [Infinite K] (L : (Fin t → K) →ₗ[K] K) : Bound 1 L := by
  classical
  refine ⟨∑ i, X i * C (L (Pi.single i (1:K))), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  · intro x
    have ex : ∑ i, x i • Pi.single i (1:K) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [map_sum, map_mul, eval_X, eval_C]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L ex

private theorem div_induct (D : ℕ) (f : (Fin t → K) → K) (hf : Bound D f)
    (P : ℕ → ((Fin t → K) → K) → Prop)
    (hc : ∀ d a, P d (fun _ => a))
    (ha : ∀ d u v, P d u → P d v → P d (fun x => u x + v x))
    (hm : ∀ d u i, Bound d u → P d u → P (d+1) (fun x => u x * x i)) :
    P D f := by
  classical
  obtain ⟨p, hp, ep⟩ := hf
  have mono (a : Fin t →₀ ℕ) (r : K) :
      ∀ d, (monomial a r).totalDegree ≤ d → P d (fun x => eval x (monomial a r)) := by
    apply induction_on_monomial (motive := fun p : MvPolynomial (Fin t) K =>
      ∀ d, p.totalDegree ≤ d → P d (fun x => eval x p))
    · intro c d _
      simpa only [eval_C] using hc d c
    · intro q i ih d hd
      by_cases hq : q = 0
      · simp only [hq, zero_mul, map_zero]
        exact hc d 0
      rw [totalDegree_mul_of_isDomain hq (X_ne_zero i), totalDegree_X] at hd
      cases d with
      | zero => omega
      | succ d =>
        have hn : q.totalDegree ≤ d := by omega
        simp only [map_mul, eval_X]
        exact hm d _ i ⟨q, hn, fun x => rfl⟩ (ih d hn)
  have sum (s : Finset (Fin t →₀ ℕ)) (hs : s ⊆ p.support) :
      P D (fun x => eval x (∑ a ∈ s, monomial a (coeff a p))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      exact hc D 0
    | @insert a s hnot ih =>
      have hsub := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hnot]
      simp only [map_add]
      apply ha
      · apply mono
        exact (totalDegree_monomial_le _ _).trans ((Finset.le_sup
          (f := fun b : Fin t →₀ ℕ => b.sum (fun _ e => e)) hsub.1).trans hp)
      · exact ih hsub.2
  have hh := sum _ (Finset.Subset.refl _)
  rw [← p.as_sum] at hh
  simpa only [ep] using hh

theorem bound_proj [Infinite K] (d : ℕ) (f : (Fin t → K) → K) (hf : Bound d f)
    (P : (Fin t → K) →ₗ[K] (Fin t → K)) : Bound d (fun x => f (P x)) := by
  apply div_induct d f hf (fun d g => Bound d (fun x => g (P x)))
  · intro k a
    exact ⟨C a, by simp, by simp⟩
  · rintro k u v ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
    exact ⟨p+q, (totalDegree_add _ _).trans (max_le hp hq), fun x => by simp [ep,eq]⟩
  · rintro k u i _ ⟨p,hp,ep⟩
    obtain ⟨q,hq,eq⟩ := bound_linear ((LinearMap.proj i).comp P)
    exact ⟨p*q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq), fun x => by simp [ep,eq]⟩

theorem diffBound [Infinite K] (d : ℕ) (f : (Fin t → K) → K) (hf : Bound (d+1) f)
    (L : (Fin t → K) →ₗ[K] K) (v : Fin t → K) :
    ∃ g : (Fin t → K) → K, Bound d g ∧ ∀ x, f x - f (x - L x • v) = L x * g x := by
  let P : (Fin t → K) →ₗ[K] (Fin t → K) := LinearMap.id - L.smulRight v
  let good := fun k (u : (Fin t → K) → K) =>
    ∃ p : MvPolynomial (Fin t) K, (p = 0 ∨ p.totalDegree < k) ∧
      ∀ x, u x - u (P x) = L x * eval x p
  have hg : good (d+1) f := by
    apply div_induct _ _ hf good
    · intro k a
      exact ⟨0, Or.inl rfl, by simp⟩
    · rintro k u w ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
      refine ⟨p+q, ?_, ?_⟩
      · by_cases hk : k = 0
        · subst k
          simp only [Nat.not_lt_zero, or_false] at hp hq
          exact Or.inl (by rw [hp,hq,add_zero])
        · right
          exact (totalDegree_add _ _).trans_lt (max_lt
            (hp.elim (by intro h; simp [h, Nat.pos_of_ne_zero hk]) id)
            (hq.elim (by intro h; simp [h, Nat.pos_of_ne_zero hk]) id))
      · intro x
        rw [map_add, mul_add, ← ep, ← eq]
        ring
    · rintro k u i hu ⟨p,hp,ep⟩
      obtain ⟨q,hq,eq⟩ := bound_proj k u hu P
      refine ⟨p*X i + q*C (v i), Or.inr ?_, ?_⟩
      · apply lt_of_le_of_lt (totalDegree_add _ _) (max_lt _ _)
        · rcases hp with rfl | hp
          · simp
          · apply lt_of_le_of_lt (totalDegree_mul _ _)
            rw [totalDegree_X]
            omega
        · apply lt_of_le_of_lt (totalDegree_mul _ _)
          rw [totalDegree_C]
          omega
      · intro x
        have hx : P x i = x i - L x * v i := rfl
        simp only [map_add, map_mul, eval_X, eval_C, eq, hx]
        linear_combination x i * ep x
  obtain ⟨p,hp,ep⟩ := hg
  refine ⟨fun x => eval x p, ⟨p, ?_, fun _ => rfl⟩, ep⟩
  rcases hp with rfl | hp
  · simp
  · omega

end ACH

namespace ACH
open MvPolynomial
variable {K : Type*} [Field K] {m n t d : ℕ}

instance altFinite (K : Type*) [Field K] (m n : ℕ) : Module.Finite K (Alt K m n) := by
  induction n with
  | zero =>
    let l : Alt K m 0 →ₗ[K] K := ⟨⟨fun f => f 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    apply Module.Finite.of_injective l
    intro f g h
    apply AlternatingMap.ext
    intro x
    rw [Subsingleton.elim x 0]
    exact h
  | succ n ih =>
    let := ih
    apply Module.Finite.of_injective (AlternatingMap.curryLeftLinearMap :
      Alt K m (n+1) →ₗ[K] (Fin m → K) →ₗ[K] Alt K m n)
    intro f g h
    change f.curryLeft = g.curryLeft at h
    apply AlternatingMap.ext
    intro x
    have hx := congrArg (fun l : (Fin m → K) →ₗ[K] Alt K m n => l (x 0) (Fin.tail x)) h
    change f (Fin.cons (x 0) (Fin.tail x)) = g (Fin.cons (x 0) (Fin.tail x)) at hx
    simpa only [Fin.cons_self_tail] using hx

def evFun (K : Type*) [Field K] (t : ℕ) :
    MvPolynomial (Fin t) K →ₗ[K] ((Fin t → K) → K) where
  toFun p x := eval x p
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp [smul_eq_C_mul]

def scalarSpace (K : Type*) [Field K] (t d : ℕ) : Submodule K ((Fin t → K) → K) :=
  (restrictTotalDegree (Fin t) K d).map (evFun K t)

theorem bmem {f : (Fin t → K) → K} : f ∈ scalarSpace K t d ↔ Bound d f := by
  simp only [scalarSpace, Submodule.mem_map, mem_restrictTotalDegree, Bound]
  exact exists_congr fun p => and_congr_right fun _ => funext_iff

instance scalarFinite (K : Type*) [Field K] (t d : ℕ) : Module.Finite K ↥(scalarSpace K t d) :=
  Module.Finite.map _ _

theorem constB (c : K) : Bound d (fun _ : Fin t → K => c) :=
  ⟨C c, by simp, fun _ => by simp⟩

theorem prodB {f g : (Fin t → K) → K} (hf : Bound d f) (hg : Bound 1 g) :
    Bound (d+1) (fun x => f x * g x) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p*q,(totalDegree_mul p q).trans (Nat.add_le_add hp hq),fun x => by rw [map_mul,ep,eq]⟩

variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def pol (K : Type*) [Field K] (t : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
    (d : ℕ) : Submodule K ((Fin t → K) → V) where
  carrier := {f | ∀ l : Module.Dual K V, (fun x => l (f x)) ∈ scalarSpace K t d}
  zero_mem' := by intro l; simp only [Pi.zero_apply, map_zero]; exact (scalarSpace K t d).zero_mem
  add_mem' := by
    intro f g hf hg l
    simp only [Pi.add_apply, map_add]; exact (scalarSpace K t d).add_mem (hf l) (hg l)
  smul_mem' := by
    intro c f hf l
    simp only [Pi.smul_apply, map_smul]; exact (scalarSpace K t d).smul_mem c (hf l)

theorem mempol {f : (Fin t → K) → V} : f ∈ pol K t V d ↔ ∀ l : Module.Dual K V,
    Bound d (fun x => l (f x)) := by
  simp only [← bmem]
  rfl

theorem constantP (v : V) : (fun _ : Fin t → K => v) ∈ pol K t V d :=
  mempol.mpr fun _ => constB _

theorem pmap {f : (Fin t → K) → V} (hf : f ∈ pol K t V d) (l : V →ₗ[K] U) :
    (fun x => l (f x)) ∈ pol K t U d :=
  mempol.mpr fun p => mempol.mp hf (p.comp l)

theorem pzero {f : (Fin t → K) → V} (hf : f ∈ pol K t V 0) (x y : Fin t → K) :
    f x = f y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  rw [map_sub]
  obtain ⟨p,hp,e⟩ := mempol.mp hf l
  dsimp only at e
  rw [← e x, ← e y, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)]
  simp

instance polyFinite (K : Type*) [Field K] (t : ℕ) (V : Type*) [AddCommGroup V]
    [Module K V] [Module.Finite K V] (d : ℕ) : Module.Finite K ↥(pol K t V d) := by
  let b := Module.finBasis K V
  let L : (pol K t V d) →ₗ[K] (Fin (Module.finrank K V) → scalarSpace K t d) :=
    { toFun := fun f i => ⟨fun x => b.coord i (f.val x), f.property (b.coord i)⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply Module.Finite.of_injective L
  intro f g h
  apply Subtype.ext
  funext x
  apply b.repr.injective
  ext i
  exact congrArg (fun z : Fin (Module.finrank K V) → scalarSpace K t d => (z i).val x) h

theorem pCancel [Infinite K] (L : (Fin t → K) →ₗ[K] K) (hL : ∃ v, L v ≠ 0)
    {f : (Fin t → K) → V} (hf : f ∈ pol K t V d) (he : ∀ x, L x • f x = 0) :
    f = 0 := by
  funext x
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨p,_,e⟩ := mempol.mp hf l
  dsimp only at e
  let q : MvPolynomial (Fin t) K := ∑ i, C (L (Pi.single i 1)) * X i
  have eq (y : Fin t → K) : eval y q = L y := by
    have hh := congrArg L ((Pi.basisFun K (Fin t)).sum_repr y)
    simpa [q, map_sum, mul_comm] using hh
  have h : q * p = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul,eq,e,map_zero]
    simpa using congrArg l (he y)
  rcases mul_eq_zero.mp h with hq|hp
  · obtain ⟨v,hv⟩ := hL
    exact (hv (by rw [← eq v,hq,map_zero])).elim
  · change l (f x) = 0
    rw [← e x,hp,map_zero]

end ACH

namespace ACH
variable {K : Type*} [Field K] [Infinite K] {m n t d : ℕ}
variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

theorem vdiff [Module.Finite K V] (L : (Fin t → K) →ₗ[K] K) (v : Fin t → K)
    {f : (Fin t → K) → V} (hf : f ∈ pol K t V (d+1)) :
    ∃ g ∈ pol K t V d, ∀ x, f x - f (x - L x • v) = L x • g x := by
  let b := Module.finBasis K V
  choose u hu eu using (fun i => diffBound d _ (mempol.mp hf (b.coord i)) L v)
  let g : (Fin t → K) → V := fun x => ∑ i, u i x • b i
  refine ⟨g,?_,?_⟩
  · have aux (i) : (fun x => u i x • b i) ∈ pol K t V d := by
      intro l
      simp only [map_smul,smul_eq_mul]
      simp_rw [mul_comm _ (l (b i))]
      exact (scalarSpace K t d).smul_mem (l (b i)) (bmem.mpr (hu i))
    have eq : g = ∑ i, (fun x => u i x • b i) := by ext x; simp [g, Finset.sum_apply]
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => aux i
  · intro x
    unfold g
    rw [Finset.smul_sum]
    simp_rw [smul_smul, ← eu, ← map_sub, Module.Basis.coord_apply]
    exact (b.sum_repr _).symm

theorem bilinearP [Module.Finite K U] {T : Type*} [AddCommGroup T] [Module K T]
    (B : V →ₗ[K] U →ₗ[K] T) (L : (Fin t → K) →ₗ[K] U)
    {f : (Fin t → K) → V} (hf : f ∈ pol K t V d) :
    (fun x => B (f x) (L x)) ∈ pol K t T (d+1) := by
  let b := Module.finBasis K U
  have eq : (fun x => B (f x) (L x)) =
      ∑ i, fun x => b.coord i (L x) • B (f x) (b i) := by
    funext x
    rw [Finset.sum_apply]
    simpa only [map_sum,map_smul,Module.Basis.coord_apply] using (congrArg (B (f x)) (b.sum_repr (L x))).symm
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  apply mempol.mpr
  intro l
  have h1 := mempol.mp hf (l.comp (B.flip (b i)))
  have h2 := bound_linear ((b.coord i).comp L)
  simp only [map_smul, smul_eq_mul]
  simp_rw [mul_comm (b.coord i (L _))]
  exact prodB h1 h2

end ACH

namespace ACH
variable {K : Type*} [Field K] {t m n d : ℕ}

abbrev Co (K : Type*) [Field K] (t m n : ℕ) := (Fin t → K) → Alt K m n
abbrev RowsMap (K : Type*) [Field K] (t m : ℕ) := (Fin t → K) →ₗ[K] (Fin m → K)

def ins (v : Fin m → K) : Alt K m (n+1) →ₗ[K] Alt K m n :=
  AlternatingMap.curryLeftLinearMap.flip v

def cut (L : RowsMap K t m) (n : ℕ) : Co K t m (n+1) →ₗ[K] Co K t m n where
  toFun f x := ins (L x) (f x)
  map_add' f g := by funext x; simp only [Pi.add_apply,map_add]
  map_smul' c f := by funext x; simp only [RingHom.id_apply,Pi.smul_apply,map_smul]

theorem ins_apply (v : Fin m → K) (f : Alt K m (n+1)) : ins v f = f.curryLeft v := rfl
theorem cut_apply (L : RowsMap K t m) (f : Co K t m (n+1)) (x) :
    cut L n f x = ins (L x) (f x) := rfl

theorem ins_sq (v : Fin m → K) (f : Alt K m (n+2)) : ins v (ins v f) = 0 := by
  apply AlternatingMap.ext
  intro w
  simp only [ins_apply, AlternatingMap.curryLeft_apply_apply, AlternatingMap.zero_apply]
  exact f.map_eq_zero_of_eq _ (i:=0) (j:=(0 : Fin (n+1)).succ) (by simp) (by simp)

theorem ins_anti (v u : Fin m → K) (f : Alt K m (n+2)) :
    ins v (ins u f) = - ins u (ins v f) := by
  have h : ∀ j, ins (n:=j) (v+u) = ins v + ins u :=
    fun j => map_add (AlternatingMap.curryLeftLinearMap.flip :
      (Fin m → K) →ₗ[K] Alt K m (j+1) →ₗ[K] Alt K m j) _ _
  have z := ins_sq (v+u) f
  rw [h,h,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
      ins_sq,ins_sq,zero_add,add_zero] at z
  exact eq_neg_of_add_eq_zero_left z

theorem hom (l : (Fin m → K) →ₗ[K] K) (f : Alt K m (n+1)) (v : Fin m → K) :
    ins v (wedgeL l f) + wedgeL l (ins v f) = (l v) • f := homotopy l f v

theorem cutP [Infinite K] (L : RowsMap K t m) (f : Co K t m (n+1))
    (hf : f ∈ pol K t _ d) : cut L n f ∈ pol K t _ (d+1) :=
  bilinearP AlternatingMap.curryLeftLinearMap L hf

theorem cut_sq (L : RowsMap K t m) (n : ℕ) (f : Co K t m (n+2)) :
    cut L n (cut L (n+1) f) = 0 := by
  funext x
  exact ins_sq _ _

theorem top_zero {L : RowsMap K t m} (hL : Function.Surjective L)
    {f : Co K t m (n+1)} (hf : f ∈ pol K t _ 0) (hc : cut L n f = 0) : f = 0 := by
  funext x
  apply AlternatingMap.ext
  intro w
  obtain ⟨y,hy⟩ := hL (w 0)
  have h : (f y).curryLeft (L y) = 0 := congrFun hc y
  have g := congrArg (fun a : Alt K m n => a (Fin.tail w)) h
  rw [hy,pzero hf y x] at g
  change f x (Fin.cons (w 0) (Fin.tail w)) = 0 at g
  rw [Fin.cons_self_tail] at g
  exact g

end ACH

namespace ACH
variable {K : Type*} [Field K] [Infinite K] {t m n d : ℕ}

def axis (K : Type*) [Field K] (i : Fin m) : Fin m → K := Pi.single i 1

/-- Remove one coordinate from a cycle by subtracting an explicit boundary.
The value left over is a contraction by the eliminated coordinate, applied to
the wedge of its dual covector with the original cycle on the hyperplane. -/
theorem reduce_cycle {L : RowsMap K t m} (hL : Function.Surjective L)
    (i : Fin m) {f : Co K t m (n+1)} (hf : f ∈ pol K t _ (d+1))
    (hc : cut L n f = 0) :
    ∃ g ∈ pol K t (Alt K m (n+2)) d, ∀ x, ∃ y : Fin t → K,
      (f - cut L (n+1) g) x =
        ins (axis K i) (wedgeL (LinearMap.proj i : (Fin m → K) →ₗ[K] K) (f y)) := by
  let e := axis K i
  let l : (Fin m → K) →ₗ[K] K := LinearMap.proj i
  have he : l e = 1 := by simp [e, l, axis]
  obtain ⟨v,hv⟩ := hL e
  let a := l.comp L
  let P : (Fin t → K) →ₗ[K] (Fin t → K) := LinearMap.id - a.smulRight v
  have hP (x) : L (P x) = L x - a x • e := by
    change L (x - a x • v) = _
    rw [map_sub, map_smul, hv]
  obtain ⟨q,hq,eq⟩ := vdiff a v hf
  change ∀ x, f x - f (P x) = a x • q x at eq
  have hfP : (fun x => f (P x)) ∈ pol K t _ (d+1) :=
    mempol.mpr fun b => bound_proj _ _ (mempol.mp hf b) P
  have identity : (cut L n q + fun x => ins e (f (P x))) = 0 := by
    apply pCancel a (show ∃ x, a x ≠ 0 from ⟨v,by simp [a,hv,he]⟩)
      ((pol K t _ (d+1)).add_mem (cutP L q hq) (pmap hfP (ins e)))
    intro x
    have hc' (y) : ins (L y) (f y) = 0 := congrFun hc y
    have hz := hc' (P x)
    rw [hP, ins_apply, map_sub, map_smul] at hz
    have hx : ins (L x) (f (P x)) = a x • ins e (f (P x)) := sub_eq_zero.mp hz
    rw [Pi.add_apply,smul_add,cut_apply,← map_smul,← eq,map_sub,hc',hx]
    abel
  refine ⟨fun x => wedgeL l (q x), pmap hq (wedgeL l), ?_⟩
  intro x
  refine ⟨P x,?_⟩
  have hx : ins (L x) (q x) = -ins e (f (P x)) :=
    eq_neg_of_add_eq_zero_left (congrFun identity x)
  have h1 := hom l (q x) (L x)
  rw [hx, map_neg, ← sub_eq_add_neg] at h1
  have h2 := hom l (f (P x)) e
  rw [he, one_smul] at h2
  change f x - ins (L x) (wedgeL l (q x)) = ins e (wedgeL l (f (P x)))
  change _ = a x • q x at h1
  rw [← eq] at h1
  rw [sub_eq_iff_eq_add.mp h1, eq_sub_iff_add_eq.mpr h2]
  abel

end ACH

namespace ACH
variable {K : Type*} [Field K] [Infinite K] {t m n d : ℕ}

theorem cycle_exact {L : RowsMap K t m} (hL : Function.Surjective L)
    {f : Co K t m (n+1)} (hf : f ∈ pol K t _ (d+1))
    (hc : cut L n f = 0) :
    ∃ g ∈ pol K t (Alt K m (n+2)) d, cut L (n+1) g = f := by
  classical
  have clear (s : Finset (Fin m)) :
      ∃ g ∈ pol K t (Alt K m (n+2)) d, ∀ i ∈ s, ∀ x,
        ins (axis K i) ((f - cut L (n+1) g) x) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,eg⟩ := ih
      have hz : cut L n (f - cut L (n+1) g) = 0 := by rw [map_sub,hc,cut_sq,sub_zero]
      obtain ⟨u,hu,eu⟩ := reduce_cycle (d:=d) (f:=f - cut L (n+1) g) hL i ((pol K t (Alt K m (n+1)) (d+1)).sub_mem hf (cutP L g hg)) hz
      refine ⟨g + u, (pol K t (Alt K m (n+2)) d).add_mem hg hu, ?_⟩
      intro j hj x
      obtain ⟨y,hy⟩ := eu x
      rw [map_add, ← sub_sub, hy]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ins_sq _ _
      · let l : (Fin m → K) →ₗ[K] K := LinearMap.proj i
        have hji : i ≠ j := by rintro rfl; contradiction
        have h0 : l (axis K j) = 0 := by simp [l, axis, Pi.single_eq_of_ne hji]
        have he := hom l ((f - cut L (n+1) g) y) (axis K j)
        rw [eg j hj y, map_zero, add_zero, h0, zero_smul] at he
        rw [ins_anti,he,map_zero,neg_zero]
  obtain ⟨g,hg,eg⟩ := clear Finset.univ
  refine ⟨g,hg,Eq.symm (sub_eq_zero.mp ?_)⟩
  funext x
  let a := (f - cut L (n+1) g) x
  have e : a.curryLeft = 0 := by
    apply (Pi.basisFun K (Fin m)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact eg j (Finset.mem_univ _) x
  apply AlternatingMap.ext
  intro w
  have h : a (Fin.cons (w 0) (Fin.tail w)) = 0 :=
    congrArg (fun p : (Fin m → K) →ₗ[K] Alt K m n => p (w 0) (Fin.tail w)) e
  rw [Fin.cons_self_tail] at h
  exact h
end ACH

/- Every nonzero row combination of a 1-generic linear matrix gives a
   surjective evaluation map. A nonzero annihilator would give a forbidden
   coefficient vector in the definition of 1-genericity. -/
namespace ACH
variable {K : Type*} [Field K] {k m t : ℕ}

def rows (A : Fin k → Fin m → Fin t → K) (a : Fin k → K) :
    (Fin t → K) →ₗ[K] (Fin m → K) where
  toFun x j := ∑ i, a i * ∑ r, A i j r * x r
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    ring

theorem rows_lin (A : Fin k → Fin m → Fin t → K)
    (a b : Fin k → K) (c : K) (x : Fin t → K) :
    rows A (b - c • a) x = rows A b x - c • rows A a x := by
  ext j
  simp only [rows, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]

theorem rows_single (A : Fin k → Fin m → Fin t → K) (i : Fin k) (x : Fin t → K)
    (j : Fin m) : rows A (Pi.single i 1) x j = ∑ r, A i j r * x r := by
  simp [rows, Pi.single_apply]

theorem rows_surj (A : Fin k → Fin m → Fin t → K)
    (hgen : ∀ (α : Fin k → K) (β : Fin m → K), α ≠ 0 → β ≠ 0 →
      ∃ r, ∑ i, ∑ l, α i * β l * A i l r ≠ 0)
    (a : Fin k → K) (ha : a ≠ 0) : Function.Surjective (rows A a) := by
  apply LinearMap.dualMap_injective_iff.mp
  intro u v huv
  let w := u - v
  let β : Fin m → K := fun j => w (Pi.single j 1)
  have hw (z : Fin m → K) : ∑ j, z j * β j = w z := by
    have e : ∑ j, z j • Pi.single j (1:K) = z := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg w e
  by_contra hne
  have hb : β ≠ 0 := by
    intro he
    apply hne
    apply LinearMap.ext
    intro z
    apply sub_eq_zero.mp
    change w z = 0
    rw [← hw, he]
    simp
  obtain ⟨r, hr⟩ := hgen a β ha hb
  apply hr
  have hz : w (rows A a (Pi.single r 1)) = 0 :=
    sub_eq_zero.mpr (DFunLike.congr_fun huv (Pi.single r 1))
  rw [← hw] at hz
  rw [Finset.sum_comm]
  refine Eq.trans ?_ hz
  apply Finset.sum_congr rfl
  intro j _
  have e : rows A a (Pi.single r 1) j = ∑ i, a i * A i j r := by
    simp [rows, Pi.single_apply]
  rw [e, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
end ACH

namespace ACH
variable {K : Type*} [Field K] {t k m : ℕ}

def pencilD (A : Fin k → Fin m → Fin t → K) (a : Fin k → K) (n : ℕ) :
    Co K t m (n+1) →ₗ[K] Co K t m n := cut (rows A a) n

/-- Pointwise, successive contractions evaluate an alternating form on the tuple
    of rows in order, including the empty tuple in degree zero. -/
private theorem eval_contract_at (x : Fin t → K)
    (D : (Fin k → K) → ∀ n, Co K t m (n+1) →ₗ[K] Co K t m n)
    (z : Fin k → Fin m → K)
    (hsingle : ∀ i n g, D (Pi.single i 1) n g x = ins (z i) (g x))
    (f : Co K t m k) (w : Fin 0 → Fin m → K) :
    contract (V := Co K t m) D f x w = f x z := by
  induction k with
  | zero =>
    rw [contract_zero]
    exact congrArg (f x) (Subsingleton.elim _ _)
  | succ k ih =>
    let D' : (Fin k → K) → ∀ n, Co K t m (n+1) →ₗ[K] Co K t m n :=
      fun a n => D (Fin.cons 0 a) n
    have h' : ∀ i n g, D' (Pi.single i 1) n g x = ins (Fin.tail z i) (g x) := by
      intro i n g
      have e : (Fin.cons 0 (Pi.single i 1) : Fin (k+1) → K) = Pi.single i.succ 1 := by
        funext j
        cases j using Fin.cases with
        | zero => simp
        | succ j => simp [Pi.single_apply]
      dsimp [D']
      rw [e]
      exact hsingle i.succ n g
    rw [contract_succ]
    have e := ih D' (Fin.tail z) h' (D (Pi.single 0 1) k f)
    refine e.trans ?_
    rw [hsingle, ins_apply, AlternatingMap.curryLeft_apply_apply]
    exact congrArg (f x) (Fin.cons_self_tail z)

theorem eval_contract (A : Fin k → Fin m → Fin t → K) (f : Alt K m k)
    (h : ∀ x : Fin t → K, f (fun i j => ∑ r, A i j r * x r) = 0) :
    contract (V := Co K t m) (pencilD A) (fun _ => f) = 0 := by
  funext x
  apply AlternatingMap.ext
  intro w
  refine (eval_contract_at x (pencilD A) (fun i j => ∑ r, A i j r * x r) ?_
    (fun _ => f) w).trans (h x)
  intro i n g
  have e : rows A (Pi.single i 1) x = fun j => ∑ r, A i j r * x r :=
    funext (rows_single A i x)
  rw [pencilD, cut_apply, e]

end ACH

namespace ACH
variable {K : Type*} [Field K] [Infinite K] {t m n k : ℕ}

/-- Exterior degree n and coefficient degree at most k-n. -/
def strand (K : Type*) [Field K] (t m k n : ℕ) : Submodule K (Co K t m n) :=
  if n ≤ k then pol K t (Alt K m n) (k-n) else ⊥

theorem strand_fin (K : Type*) [Field K] (t m k n : ℕ) :
    Module.Finite K ↥(strand K t m k n) := by
  unfold strand
  by_cases h : n ≤ k
  · rw [if_pos h]; infer_instance
  · rw [if_neg h]; infer_instance

theorem strand_map (L : RowsMap K t m) {f : Co K t m (n+1)}
    (hf : f ∈ strand K t m k (n+1)) : cut L n f ∈ strand K t m k n := by
  unfold strand at hf
  split at hf
  next hn =>
    rw [strand, if_pos (show n ≤ k by omega), show k-n = k-(n+1)+1 by omega]
    exact cutP L f hf
  next =>
    rw [Submodule.mem_bot] at hf
    simp [hf]

theorem strand_top {L : RowsMap K t m} (hL : Function.Surjective L)
    (hn : k ≤ n+1) {f : Co K t m (n+1)} (hf : f ∈ strand K t m k (n+1))
    (hc : cut L n f = 0) : f = 0 := by
  unfold strand at hf
  split at hf
  · rw [Nat.sub_eq_zero_of_le hn] at hf
    exact top_zero hL hf hc
  · simpa using hf

theorem strand_exact {L : RowsMap K t m} (hL : Function.Surjective L)
    {f : Co K t m (n+1)} (hf : f ∈ strand K t m k (n+1)) (hc : cut L n f = 0) :
    ∃ g ∈ strand K t m k (n+2), cut L (n+1) g = f := by
  by_cases hn : k ≤ n+1
  · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (strand_top hL hn hf hc).symm⟩
  rw [strand, if_pos (show n+1 ≤ k by omega), show k-(n+1) = k-(n+2)+1 by omega] at hf
  rw [strand, if_pos (show n+2 ≤ k by omega)]
  exact cycle_exact hL hf hc

theorem alt_vanish [IsAlgClosed K] (A : Fin k → Fin m → Fin t → K)
    (hs : ∀ a, a ≠ 0 → Function.Surjective (rows A a)) (f : Alt K m k)
    (h : ∀ x : Fin t → K, f (fun i j => ∑ r, A i j r * x r) = 0) : f = 0 := by
  have h0 : (fun _ : Fin t → K => f) = 0 := by
    refine contract_eq_zero (V := Co K t m) (strand K t m k) (pencilD A)
      (strand_fin K t m k) (fun a _ _ hf => strand_map (rows A a) hf)
      (fun a n x => cut_sq _ n x) ?_ ?_
      (fun a ha _ _ hf hc => strand_exact (hs a ha) hf hc)
      (fun a ha _ hn _ hf hc => strand_top (hs a ha) hn hf hc) _ ?_ (eval_contract A f h)
    · intro a b j g
      funext x
      exact ins_anti (rows A a x) (rows A b x) (g x)
    · intro a b c j g
      funext x
      simp only [pencilD, cut_apply, ins_apply, rows_lin, map_sub, map_smul,
        Pi.sub_apply, Pi.smul_apply]
    · rw [strand, if_pos le_rfl]
      exact constantP _
  exact congrFun h0 0
end ACH

namespace ACH

variable {K : Type*} [Field K] {k m t : ℕ}

def row (A : Fin k → Fin m → Fin t → K) (i : Fin k) (x : Fin t → K) (j : Fin m) : K :=
  ∑ r, A i j r * x r

private def pickColumns (J : {J : Finset (Fin m) // J.card = k}) :
    (Fin m → K) →ₗ[K] (Fin k → K) where
  toFun v l := v (J.1.orderEmbOfFin J.2 l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def minor (J : {J : Finset (Fin m) // J.card = k}) : Alt K m k :=
  Matrix.detRowAlternating.compLinearMap (pickColumns J)

private lemma minor_apply (J : {J : Finset (Fin m) // J.card = k}) (v : Fin k → Fin m → K) :
    minor J v = (Matrix.of fun i l => v i (J.1.orderEmbOfFin J.2 l)).det := rfl

/-- Coordinate vectors indexed by the selected columns, in order. -/
private def testRows (J : {J : Finset (Fin m) // J.card = k}) (i : Fin k) (j : Fin m) : K :=
  if J.1.orderEmbOfFin J.2 i = j then 1 else 0

private lemma minor_same (J : {J : Finset (Fin m) // J.card = k}) :
    minor J (testRows J : Fin k → Fin m → K) = 1 := by
  have he : (Matrix.of fun i l => testRows J i (J.1.orderEmbOfFin J.2 l)) =
      (1 : Matrix (Fin k) (Fin k) K) := by
    ext i l
    simp [testRows, Matrix.one_apply, (J.1.orderEmbOfFin J.2).injective.eq_iff]
  rw [minor_apply, he, Matrix.det_one]

private lemma minor_other (I J : {J : Finset (Fin m) // J.card = k}) (hne : I ≠ J) :
    minor I (testRows J : Fin k → Fin m → K) = 0 := by
  have hs : ¬ J.val ⊆ I.val := by
    intro hs
    apply hne
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [I.property, J.property])).symm
  obtain ⟨j, hj, hnot⟩ := Finset.not_subset.mp hs
  obtain ⟨i, hi⟩ : ∃ i : Fin k, J.val.orderEmbOfFin J.property i = j := by
    change j ∈ Set.range (J.val.orderEmbOfFin J.property)
    rw [Finset.range_orderEmbOfFin]
    exact hj
  rw [minor_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  have ne : J.val.orderEmbOfFin J.property i ≠ I.val.orderEmbOfFin I.property l := by
    rw [hi]
    intro hh
    apply hnot
    rw [hh]
    exact I.val.orderEmbOfFin_mem I.property _
  simp [testRows, ne]

private lemma eval_minor (A : Fin k → Fin m → Fin t → K) (x : Fin t → K)
    (J : {J : Finset (Fin m) // J.card = k}) :
    MvPolynomial.aeval x ((Matrix.of fun i l => ∑ r : Fin t,
      MvPolynomial.C (A i (J.1.orderEmbOfFin J.2 l) r) * MvPolynomial.X r).det) =
    minor J (fun i => row A i x) := by
  rw [AlgHom.map_det, minor_apply]
  congr 1
  ext i l
  change MvPolynomial.aeval x (∑ r : Fin t,
    MvPolynomial.C (A i (J.1.orderEmbOfFin J.2 l) r) * MvPolynomial.X r) =
    row A i x (J.1.orderEmbOfFin J.2 l)
  simp [row]

private def applyRows (v : Fin k → Fin m → K) : Alt K m k →ₗ[K] K where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A relation on polynomial minors yields an alternating form vanishing
on the given rows. The coordinate test tuples recover its coefficients. -/
theorem indep_of_alt (A : Fin k → Fin m → Fin t → K)
    (h : ∀ f : Alt K m k, (∀ x, f (fun i => row A i x) = 0) → f = 0) :
    LinearIndependent K (fun J : {J : Finset (Fin m) // J.card = k} =>
      (Matrix.of fun i l => ∑ r : Fin t,
        MvPolynomial.C (A i (J.1.orderEmbOfFin J.2 l) r) * MvPolynomial.X r).det) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc J hJ
  have hf : (∑ I ∈ s, c I • (minor I : Alt K m k)) = 0 := by
    apply h
    intro x
    change applyRows (fun i => row A i x) (∑ I ∈ s, c I • (minor I : Alt K m k)) = 0
    have e := congrArg (MvPolynomial.aeval x) hc
    simp only [map_sum, map_smul, eval_minor, map_zero] at e
    rw [map_sum]
    simp only [map_smul]
    exact e
  have hi := congrArg (applyRows (K := K) (testRows J)) hf
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem J hJ] at hi
  · rw [map_smul] at hi
    change c J • minor (K := K) J (testRows J) = (0 : K) at hi
    simpa [minor_same] using hi
  · intro I _ hne
    rw [map_smul]
    change c I • minor (K := K) I (testRows J) = (0 : K)
    rw [minor_other I J hne, smul_zero]

end ACH

end

theorem solution (K : Type*) [Field K] [IsAlgClosed K]
    {t k m : ℕ} (hkm : k ≤ m) (A : Fin k → Fin m → Fin t → K)
    (hgen : ∀ (α : Fin k → K) (β : Fin m → K), α ≠ 0 → β ≠ 0 →
      ∃ r, ∑ i, ∑ l, α i * β l * A i l r ≠ 0) :
    LinearIndependent K (fun J : {J : Finset (Fin m) // J.card = k} =>
      (Matrix.of fun i l => ∑ r : Fin t,
        MvPolynomial.C (A i (J.1.orderEmbOfFin J.2 l) r) * MvPolynomial.X r).det) := by
  apply ACH.indep_of_alt A
  intro f hf
  exact ACH.alt_vanish A (ACH.rows_surj A hgen) f hf
