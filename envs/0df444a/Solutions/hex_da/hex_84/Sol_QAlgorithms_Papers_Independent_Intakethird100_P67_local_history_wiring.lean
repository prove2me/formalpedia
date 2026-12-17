-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.local_history_wiring
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T06:42:09.740622+00:00
-- url     : https://prove2.me/submissions/e20e4b93-1314-47d2-b8f1-bb0ea7911a16
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d0.hex_96.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_controlled_reference_block
import Theorems.hex_3d.hex_cc.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_physical_swap_schedule
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakethird100.P67
open scoped ComplexOrder Matrix ComplexConjugate Kronecker
noncomputable section
namespace GroupPulses
variable {D : Type} [Fintype D] [DecidableEq D]
abbrev M (X : Type) := Matrix X X ℂ
def seq (V : ℕ → M D) (l : ℕ) := (List.range l).foldl (fun A i => V i * A) 1
lemma step (V : ℕ → M D) (l : ℕ) : seq V (l+1) = V l * seq V l := by simp [seq,List.range_succ]
def after (m : ℕ) (B F : ℕ → M D) (i : ℕ) : M D :=
  if i % m + 1 = m then B (i/m) * F (i/m) else 1
lemma chunks (m : ℕ) (hm : 1 ≤ m) (B F A R : ℕ → M D)
    (h : ∀ j, F j * (A j)^m = R j) (l : ℕ) :
    seq (fun i => after m B F i * A (i/m)) (l*m) = seq (fun j => B j * R j) l := by
  let V := fun i => after m B F i * A (i/m)
  have div (i j : ℕ) (hj : j < m) : (i*m+j)/m = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hj,zero_add]
  have rem (i j : ℕ) (hj : j < m) : (i*m+j)%m = j := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have partialBlock (i j : ℕ) (hj : j < m) :
      seq V (i*m+j) = (A i)^j * seq V (i*m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,step,ih (by omega)]
      unfold V after
      rw [div i j (by omega),rem i j (by omega),if_neg (by omega),Matrix.one_mul,
        pow_succ',Matrix.mul_assoc]
  induction l with
  | zero => simp [seq]
  | succ i ih =>
    change seq V ((i+1)*m) = _
    rw [Nat.succ_mul,show i*m+m = i*m+(m-1)+1 by omega,step,partialBlock i (m-1) (by omega),step]
    change seq V (i*m) = _ at ih
    rw [ih]
    have hv : V (i*m+(m-1)) = B i * F i * A i := by
      unfold V after
      rw [div i _ (by omega),rem i _ (by omega),if_pos (by omega)]
    rw [hv,← Matrix.mul_assoc,Matrix.mul_assoc (B i * F i),← pow_succ',Nat.sub_add_cancel hm,
      Matrix.mul_assoc (B i),h]
end GroupPulses

namespace GroupPulses
variable {I D X : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype X]
abbrev H (I : Type) (l : ℕ) := Fin l → I
def coeff (U : ℕ → M I) : (l : ℕ) → H I l → H I l → ℂ
  | 0, _, _ => 1
  | l+1, a, d => U l (a 0) (d 0) * coeff U l (fun j => a j.succ) (fun j => d j.succ)
omit [DecidableEq I] in
lemma splitSum {Y : Type} [AddCommMonoid Y] {l : ℕ} (f : H I (l+1) → Y) :
    ∑ h, f h = ∑ b : I, ∑ h : H I l, f (Fin.cons b h) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l+1) => I)) f,Fintype.sum_prod_type]
  rfl
lemma ortho (U : ℕ → M I) (hu : ∀ i, U i ∈ unitary _) (l : ℕ) (a b : H I l) :
    ∑ h, star (coeff U l h a) * coeff U l h b = if a=b then 1 else 0 := by
  induction l with
  | zero => simp [coeff,Subsingleton.elim a b]
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l+1) => I)
    obtain ⟨⟨x,d⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨y,f⟩,rfl⟩ := e.surjective b
    rw [splitSum]
    simp only [e.injective.eq_iff]
    change ∑ i, ∑ h, star (coeff U (l+1) (Fin.cons i h) (Fin.cons x d)) *
        coeff U (l+1) (Fin.cons i h) (Fin.cons y f) = _
    simp only [coeff,Fin.cons_zero,Fin.cons_succ,star_mul]
    have hxy : ∑ i, star (U l i x) * U l i y = if x=y then 1 else 0 := by
      change ((U l)ᴴ * U l) x y = _
      rw [show (U l)ᴴ * U l = 1 from (hu l).1, Matrix.one_apply]
    have g (a b c d : ℂ) : a*b*(c*d) = b*c*(a*d) := by ring
    simp_rw [show ∀ h i, star (coeff U l h d) * star (U l i x) * (U l i y * coeff U l h f) = _ from fun h i => g _ _ _ _,← Finset.mul_sum,ih,← Finset.sum_mul,hxy]
    by_cases hd : d=f <;> simp [hd]
def mix {l : ℕ} (U : ℕ → M I) (E : H I l → Matrix X D ℂ) (d : H I l) :=
  ∑ h, coeff U l h d • E h
omit [Fintype D] in
lemma mix_unit {l : ℕ} (U : ℕ → M I) (hu : ∀ i, U i ∈ unitary _)
    (R : H I l → Matrix X D ℂ) (hr : ∀ a b, (R a)ᴴ * R b = if a=b then 1 else 0)
    (a b : H I l) : (mix U R a)ᴴ * mix U R b = if a=b then 1 else 0 := by
  unfold mix
  simp only [conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,hr,smul_ite,smul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,smul_smul]
  simp_rw [show ∀ x, coeff U l x b * star (coeff U l x a) = _ from fun x => mul_comm _ _]
  rw [← Finset.sum_smul,ortho U hu]
  split <;> simp
def row (J : Matrix (D × I) D ℂ) (b : I) := J.submatrix (fun x => (x,b)) id
lemma transfer (B : M D) (U : M I) (hu : U ∈ unitary _) (W : M (D × I))
    (E J : Matrix (D × I) D ℂ) (hj : J = ((B ⊗ₖ Uᴴ) * W) * E) (a : I) :
    row (((B ⊗ₖ (1 : M I)) * W) * E) a = ∑ b, U a b • row J b := by
  have h : ((B ⊗ₖ (1 : M I)) * W) * E = ((1 : M D) ⊗ₖ U) * J := by
    rw [hj,← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,
      show U * Uᴴ = 1 from hu.2]
  rw [h]
  ext
  simp [row,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq I] [DecidableEq D] in
lemma mix_step (U : ℕ → M I) (l : ℕ) (G : M X)
    (E : H I l → Matrix X D ℂ) (E' : H I (l+1) → Matrix X D ℂ)
    (J T : Matrix (D × I) D ℂ)
    (ht : ∀ a, row T a = ∑ b, U l a b • row J b)
    (he : ∀ d, G * E d = ∑ a : I, E' (Fin.cons a d) * row T a) (d : H I l) :
    G * mix U E d = ∑ b : I, mix U E' (Fin.cons b d) * row J b := by
  unfold mix
  simp only [Matrix.mul_sum,Matrix.mul_smul,he,ht,Finset.smul_sum]
  simp_rw [splitSum (fun h => coeff U (l+1) h _ • E' h)]
  simp only [Matrix.sum_mul,Matrix.smul_mul,coeff,Fin.cons_zero,Fin.cons_succ]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [smul_smul,mul_comm (coeff U l _ d)]
omit [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype X] in
lemma mix_rows {l : ℕ} {Y A : Type} [Fintype Y] [Fintype A] (U : ℕ → M I)
    (E : H I l → Matrix X D ℂ) (R : H I l → Matrix Y A ℂ)
    (Z : M D) (f : Y → X) (g : A → D)
    (he : ∀ d, (E d).submatrix f id = R d * Z.submatrix g id) (d : H I l) :
    (mix U E d).submatrix f id = mix U R d * Z.submatrix g id := by
  unfold mix
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul,← he]
  ext; simp [Matrix.sum_apply]
end GroupPulses
open GroupPulses
set_option maxHeartbeats 2500000 in
theorem solution :
    ∃ (B : ℝ) (F : EmulatorFamily), 0 < B ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m → ∀ h : Fin T → Fin k,
      let cost := B * (4 * (T : ℝ) + 1) * m
      let L := (4*T+1)*m
      let C := F n k a T m h
      ∃ plan : List (ℕ × Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate C.N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin C.N)
          (p : Qubits C.N → Qubits C.N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      (C.copies : ℝ) ≤ cost ∧
      ((plan.map Prod.fst).sum : ℕ) ≤ cost * n ∧
      ∃ (prep : Matrix (Qubits C.N) (Qubits C.N) ℂ)
        (G : ℕ → Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (plan.map Prod.snd).foldl (fun V g => g * V) 1 =
        (List.range L).foldl (fun V i => G i * V) 1 * prep ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (B' : ℕ → Matrix D D ℂ)
        (S : ℕ → Matrix (D × Qubits n) (D × Qubits n) ℂ),
      let z : D → D × Qubits n := fun x => (x,fun _ => false)
      let P := fun i => (S i).submatrix z z
      let θ := Real.pi / m
      let V := fun i => B' i * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P i)
      let J := fun i => ((B' i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S i)).submatrix id z
      IsDensityMatrix σ ∧
      (∀ i < L, B' i ∈ unitary _ ∧ (S i)ᴴ = S i ∧ S i * S i = 1 ∧ P i * P i = P i) ∧
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (E : (i : ℕ) → (Fin i → Qubits n) → Matrix (Qubits C.N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits C.N)
        (R : (Fin L → Qubits n) → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => C.ports (.inl l)
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      σ.submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity (act u (phi a)) ∧
      ((List.range L).foldl (fun A i => V i * A) 1).submatrix f f =
        ((historyUnitary (transportedGate u W) h)ᴴ ⊗ₖ Id) *
        (historyUnitary W h ⊗ₖ Id).submatrix flip id ∧
      (∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
        densityConjugation prep (C.initial (inputOutputRecords phi u) rho) =
          E 0 default * (rho ⊗ₖ σ) * (E 0 default)ᴴ) ∧
      (∀ i < L, ∀ d, G i * E i d =
        ∑ b : Qubits n, E (i+1) (Fin.cons b d) * (J i).submatrix (fun x => (x,b)) id) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (E L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by
  classical
  obtain ⟨B,F,hB,hF⟩ := physical_swap_schedule
  refine ⟨B,F,hB,?_⟩
  intro n k hk a T m hm h cost L C
  obtain ⟨plan,hg,hc,hw,prep,G,hplan,hs⟩ := hF n k hk a T m hm h
  refine ⟨plan,hg,hc,hw,prep,G,hplan,?_⟩
  intro phi hphi U u W
  obtain ⟨r,σ,post,c,v,hdata⟩ := hs phi hphi U
  let D0 := Qubits n × Qubits r
  let θ := Real.pi / m
  let F0 := fun j => Matrix.diagonal (fun x : D0 => if c j x.2 then (1 : ℂ) else -1)
  let Refl := fun j => Matrix.of fun x y : D0 => if x.2 = y.2 then
    if c j x.2 then sampleReflection (v j) x.1 y.1 else
      (1 : Matrix (Qubits n) (Qubits n) ℂ) x.1 y.1 else 0
  let Swap := fun j => Matrix.of fun x y : D0 × Qubits n =>
    if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
  let Ins := fun j => Matrix.of fun (x : D0 × Qubits n) (y : D0) =>
    if x.1 = y then v j x.2 else 0
  let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
  let J0 := fun i => (((B0 i) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
    ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))) * Ins (i/m)
  obtain ⟨hσ,hv,w,E,s,e,R,hinit,hprod,hprep,hstep,hport,hoff,hr,he⟩ := hdata
  have hb (j : ℕ) := controlled_reference_block (c j) (v j) (hv j).2 (fun _ => false) m hm
  choose A S hA using hb
  let Us := fun i => A (i/m)
  have hu (i) : Us i ∈ unitary _ := (hA (i/m)).1
  refine ⟨r,?_⟩
  intro D
  refine ⟨σ,B0,fun i => S (i/m),?_⟩
  intro z P θ' V J
  refine ⟨hσ,?_,w,fun i => mix Us (E i),s,e,mix Us R,?_⟩
  · intro i _
    obtain ⟨_,_,hh,hi,hp,hf,_⟩ := hA (i/m)
    refine ⟨?_,hh,hi,hp⟩
    unfold B0
    split
    · exact mul_mem (hv _).1 hf
    exact one_mem _
  intro p f flip Id
  refine ⟨hinit,?_,?_,?_,hport,hoff,mix_unit Us hu R hr,?_⟩
  · let Z := fun j => (1 : M D) + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) •
        (S j).submatrix z z
    have hfix (j) : F0 j * Z j ^ m = Refl j := (hA j).2.2.2.2.2.2.1
    have hseq : seq V L = seq (fun j => post j * Refl j) (4*T+1) :=
      chunks m hm post F0 Z Refl hfix (4*T+1)
    exact (congrArg (fun X : M D => X.submatrix f f) hseq).trans hprod
  · intro rho hrho
    have h0 : mix Us (E 0) default = E 0 default := by
      simp [mix,coeff]
      exact congrArg (E 0) (Subsingleton.elim _ _)
    dsimp only
    rw [h0]
    exact hprep rho hrho
  · intro i hi d
    refine mix_step Us i (G i) (E i) (E (i+1)) (J i) (J0 i) ?_ (hstep i hi) d
    exact transfer (B0 i) (Us i) (hu i) ((Real.cos θ : ℂ) • 1 +
      (Complex.I * Real.sin θ) • Swap (i/m)) (Ins (i/m)) (J i) ((hA (i/m)).2.2.2.2.2.2.2 (B0 i))
  intro d x
  exact mix_rows Us (E L) R (1 : M D) (fun a => e (x,a)) (fun b => (x,b)) (fun t => he t x) d
