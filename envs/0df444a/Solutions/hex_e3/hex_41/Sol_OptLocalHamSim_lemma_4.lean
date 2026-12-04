-- Prove2me | solution 1 for OptLocalHamSim.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:38:40.489607+00:00
-- url     : https://prove2.me/submissions/100c5c92-808f-4ea5-b9f2-90da67a55463

import Mathlib
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_e1.hex_6b.Def_OptLocalHamSim_boxOf
import Theorems.hex_2a.hex_72.Thm_OptLocalHamSim_lemma_27

section
open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.Lem4

open OptLocalHamSim NormedSpace

/-! ### Combinatorial data: the layers -/

/-- A signed box. -/
abbrev SBox : Type := (List ℕ × List ℕ) × Bool

def setNth (l : List ℕ) (j v : ℕ) : List ℕ :=
  (List.range l.length).map fun i => if i = j then v else l.getD i 0

/-- Number of buffers when a side of length `s` is cut. -/
def nbuf (s ℓ : ℕ) : ℕ := (s - ℓ) / (2 * ℓ)

/-- Lower end of the `i`-th extended core. -/
def elo (ℓ i : ℕ) : ℕ := if i = 0 then 0 else 2 * ℓ * i - ℓ

/-- Upper end of the `i`-th extended core. -/
def ehi (s ℓ i : ℕ) : ℕ := if i = nbuf s ℓ then s else 2 * ℓ * i + 2 * ℓ

def sub (Y : SBox) (j off len : ℕ) (b : Bool) : SBox :=
  ((setNth Y.1.1 j (Y.1.1.getD j 0 + off), setNth Y.1.2 j len), b)

/-- Extended cores of parity `p`. -/
def coresOf (j ℓ p : ℕ) (Y : SBox) : List SBox :=
  (List.range (nbuf (Y.1.2.getD j 0) ℓ + 1)).flatMap fun i =>
    if i % 2 = p then
      [sub Y j (elo ℓ i) (ehi (Y.1.2.getD j 0) ℓ i - elo ℓ i) Y.2]
    else []

def bufsOf (j ℓ : ℕ) (Y : SBox) : List SBox :=
  (List.range (nbuf (Y.1.2.getD j 0) ℓ)).map fun k => sub Y j (2 * ℓ * k + ℓ) ℓ (!Y.2)

def refine (ℓ : ℕ) (lay : List (List SBox)) (j : ℕ) : List (List SBox) :=
  lay.flatMap fun layer =>
    [layer.flatMap (coresOf j ℓ 1), layer.flatMap (bufsOf j ℓ), layer.flatMap (coresOf j ℓ 0)]

def init (Ls : List ℕ) : List (List SBox) :=
  [[((Ls.map fun _ => 0, Ls), true)]]

def layersAt (Ls : List ℕ) (ℓ k : ℕ) : List (List SBox) :=
  (List.range k).foldl (refine ℓ) (init Ls)

def layersOf (a : List ℕ × ℕ) : List (List SBox) := layersAt a.1 a.2 a.1.length

/-! ### Computability -/

section Prim

open Primrec

variable {α : Type} [Primcodable α]

lemma pr_setNth {f : α → List ℕ} {g h : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => setNth (f a) (g a) (h a) := by
  unfold setNth
  refine list_map (list_range.comp (list_length.comp hf)) ?_
  show Primrec₂ fun (a : α) (i : ℕ) => if i = g a then h a else (f a).getD i 0
  refine Primrec.ite (Primrec.eq.comp snd (hg.comp fst)) (hh.comp fst) ?_
  exact (list_getD 0).comp (hf.comp fst) snd

lemma pr_nbuf {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => nbuf (f a) (g a) := by
  unfold nbuf
  exact nat_div.comp (nat_sub.comp hf hg) (nat_mul.comp (const 2) hg)

lemma pr_elo {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => elo (f a) (g a) := by
  unfold elo
  exact Primrec.ite (Primrec.eq.comp hg (const 0)) (const 0)
    (nat_sub.comp (nat_mul.comp (nat_mul.comp (const 2) hf) hg) hf)

lemma pr_ehi {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => ehi (f a) (g a) (h a) := by
  unfold ehi
  exact Primrec.ite (Primrec.eq.comp hh (pr_nbuf hf hg)) hf
    (nat_add.comp (nat_mul.comp (nat_mul.comp (const 2) hg) hh) (nat_mul.comp (const 2) hg))

lemma pr_sub {Y : α → SBox} {j off len : α → ℕ} {b : α → Bool} (hY : Primrec Y)
    (hj : Primrec j) (ho : Primrec off) (hl : Primrec len) (hb : Primrec b) :
    Primrec fun a => sub (Y a) (j a) (off a) (len a) (b a) := by
  unfold sub
  have h1 : Primrec fun a => (Y a).1.1 := fst.comp (fst.comp hY)
  have h2 : Primrec fun a => (Y a).1.2 := snd.comp (fst.comp hY)
  exact Primrec.pair (Primrec.pair
    (pr_setNth h1 hj (nat_add.comp ((list_getD 0).comp h1 hj) ho))
    (pr_setNth h2 hj hl)) hb

lemma pr_coresOf {j ℓ : α → ℕ} {Y : α → SBox} (p : ℕ) (hj : Primrec j) (hℓ : Primrec ℓ)
    (hY : Primrec Y) : Primrec fun a => coresOf (j a) (ℓ a) p (Y a) := by
  unfold coresOf
  have hs : Primrec fun a => (Y a).1.2.getD (j a) 0 :=
    (list_getD 0).comp (snd.comp (fst.comp hY)) hj
  refine list_flatMap (list_range.comp (succ.comp (pr_nbuf hs hℓ))) ?_
  show Primrec₂ fun (a : α) (i : ℕ) => if i % 2 = p then
      [sub (Y a) (j a) (elo (ℓ a) i) (ehi ((Y a).1.2.getD (j a) 0) (ℓ a) i - elo (ℓ a) i) (Y a).2]
    else []
  refine Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const p)) ?_ (const [])
  refine list_cons.comp ?_ (const [])
  have e1 : Primrec fun x : α × ℕ => elo (ℓ x.1) x.2 := pr_elo (hℓ.comp fst) snd
  exact pr_sub (hY.comp fst) (hj.comp fst) e1
    (nat_sub.comp (pr_ehi (hs.comp fst) (hℓ.comp fst) snd) e1) (snd.comp (hY.comp fst))

lemma pr_bufsOf {j ℓ : α → ℕ} {Y : α → SBox} (hj : Primrec j) (hℓ : Primrec ℓ)
    (hY : Primrec Y) : Primrec fun a => bufsOf (j a) (ℓ a) (Y a) := by
  unfold bufsOf
  have hs : Primrec fun a => (Y a).1.2.getD (j a) 0 :=
    (list_getD 0).comp (snd.comp (fst.comp hY)) hj
  refine list_map (list_range.comp (pr_nbuf hs hℓ)) ?_
  show Primrec₂ fun (a : α) (k : ℕ) => sub (Y a) (j a) (2 * ℓ a * k + ℓ a) (ℓ a) (!(Y a).2)
  exact pr_sub (hY.comp fst) (hj.comp fst)
    (nat_add.comp (nat_mul.comp (nat_mul.comp (const 2) (hℓ.comp fst)) snd) (hℓ.comp fst))
    (hℓ.comp fst) (Primrec.not.comp (snd.comp (hY.comp fst)))

lemma pr_refine {ℓ j : α → ℕ} {lay : α → List (List SBox)} (hℓ : Primrec ℓ)
    (hl : Primrec lay) (hj : Primrec j) : Primrec fun a => refine (ℓ a) (lay a) (j a) := by
  unfold OptLocalHamSim.Dev.Lem4.refine
  refine list_flatMap hl ?_
  show Primrec₂ fun (a : α) (layer : List SBox) =>
    [layer.flatMap (coresOf (j a) (ℓ a) 1), layer.flatMap (bufsOf (j a) (ℓ a)),
      layer.flatMap (coresOf (j a) (ℓ a) 0)]
  have hc : ∀ p, Primrec fun x : α × List SBox => x.2.flatMap (coresOf (j x.1) (ℓ x.1) p) := by
    intro p
    refine list_flatMap snd ?_
    exact pr_coresOf p (hj.comp (fst.comp fst)) (hℓ.comp (fst.comp fst)) snd
  have hb : Primrec fun x : α × List SBox => x.2.flatMap (bufsOf (j x.1) (ℓ x.1)) := by
    refine list_flatMap snd ?_
    exact pr_bufsOf (hj.comp (fst.comp fst)) (hℓ.comp (fst.comp fst)) snd
  exact list_cons.comp (hc 1) (list_cons.comp hb (list_cons.comp (hc 0) (const [])))

lemma pr_layersOf : Primrec layersOf := by
  unfold layersOf layersAt
  have h1 : Primrec fun a : List ℕ × ℕ => List.range a.1.length :=
    list_range.comp (list_length.comp fst)
  have h2 : Primrec fun a : List ℕ × ℕ => init a.1 := by
    unfold init
    have hz : Primrec fun a : List ℕ × ℕ => a.1.map fun _ => (0 : ℕ) :=
      list_map fst (const 0).to₂
    have hb : Primrec fun a : List ℕ × ℕ => (((a.1.map fun _ => (0:ℕ)), a.1), true) :=
      Primrec.pair (Primrec.pair hz fst) (const true)
    exact list_cons.comp (list_cons.comp hb (const [])) (const [])
  have h3 : Primrec₂ fun (a : List ℕ × ℕ) (x : List (List SBox) × ℕ) =>
      OptLocalHamSim.Dev.Lem4.refine a.2 x.1 x.2 :=
    pr_refine (snd.comp fst) (fst.comp snd) (snd.comp snd)
  exact (list_foldl h1 h2 h3).of_eq (fun _ => rfl)

end Prim

/-! ### Matrix lemmas -/

section Mat

variable {n : Type} [Fintype n] [DecidableEq n]

lemma evol_eq (G : Matrix n n ℂ) (s : ℝ) : evol G s = exp (s • ((-Complex.I) • G)) := by
  unfold evol
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  ring

lemma evol_neg_eq (G : Matrix n n ℂ) (s : ℝ) : evol G (-s) = exp (s • (-((-Complex.I) • G))) := by
  rw [evol_eq, neg_smul, smul_neg]

lemma evol_conjTranspose (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) :
    (evol G s)ᴴ = evol G (-s) := by
  rw [evol_neg_eq, evol_eq, ← Matrix.exp_conjTranspose]
  congr 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hG.eq]
  simp

lemma evol_mul_neg (G : Matrix n n ℂ) (s : ℝ) : evol G s * evol G (-s) = 1 := by
  have hc : Commute (s • ((-Complex.I) • G)) (s • (-((-Complex.I) • G))) :=
    ((Commute.refl _).neg_right.smul_left s).smul_right s
  rw [evol_neg_eq, evol_eq, ← Matrix.exp_add_of_commute _ _ hc]
  simp [exp_zero]

lemma evol_neg_mul (G : Matrix n n ℂ) (s : ℝ) : evol G (-s) * evol G s = 1 := by
  have := evol_mul_neg G (-s)
  rwa [neg_neg] at this

lemma evol_unitary (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) :
    evol G s ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, evol_conjTranspose G hG]
  exact ⟨evol_neg_mul G s, evol_mul_neg G s⟩

lemma evol_zero_time (G : Matrix n n ℂ) : evol G 0 = 1 := by
  unfold evol
  simp [exp_zero]

lemma evol_zero_mat (s : ℝ) : evol (0 : Matrix n n ℂ) s = 1 := by
  unfold evol
  simp [exp_zero]

lemma evol_add (G K : Matrix n n ℂ) (hc : Commute G K) (s : ℝ) :
    evol (G + K) s = evol G s * evol K s := by
  unfold evol
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)

lemma evol_commute (G K : Matrix n n ℂ) (hc : Commute G K) (s u : ℝ) :
    Commute (evol G s) (evol K u) := by
  unfold evol
  exact ((hc.smul_left _).smul_right _).exp

lemma norm_unitary_sub (a b c d : Matrix n n ℂ) (ha : a ∈ unitary (Matrix n n ℂ))
    (hd : d ∈ unitary (Matrix n n ℂ)) : ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  have e : a * b - c * d = a * (b - d) + (a - c) * d := by
    rw [mul_sub, sub_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ ha, CStarRing.norm_mul_mem_unitary _ hd, add_comm]

/-- The comparison of the two interaction pictures. -/
lemma compare (H P Q S : Matrix n n ℂ) (hH : H.IsHermitian) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (hS : S.IsHermitian) (hV : H - P = S - Q) (t ε : ℝ) (ht : |t| ≤ 1)
    (hε : 0 ≤ ε) (hb : ∀ s : ℝ, |s| ≤ 1 → ‖heis P s (S - Q) - heis Q s (S - Q)‖ ≤ ε) :
    ‖evol H t - evol P t * evol Q (-t) * evol S t‖ ≤ ε := by
  set V := S - Q with hVdef
  set F : ℝ → Matrix n n ℂ := fun s => evol P (-s) * evol H s with hF
  set Gi : ℝ → Matrix n n ℂ := fun s => evol S (-s) * evol Q s with hGi
  have hheis : ∀ (G : Matrix n n ℂ), G.IsHermitian → ∀ s (O : Matrix n n ℂ),
      heis G s O = evol G (-s) * O * evol G s := by
    intro G hG s O
    unfold heis
    rw [evol_conjTranspose G hG]
  have hFd : ∀ s, HasDerivAt F (((-Complex.I) • heis P s V) * F s) s := by
    intro s
    have e : F = fun u : ℝ => exp (u • (-((-Complex.I) • P))) * exp (u • ((-Complex.I) • H)) := by
      funext u
      simp only [hF]
      rw [evol_neg_eq, evol_eq]
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-((-Complex.I) • P)) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H) s
    have h3 := (h1.mul h2).congr_of_eventuallyEq (f₁ := F)
      (Filter.Eventually.of_forall (fun u => congrFun e u))
    refine h3.congr_deriv ?_
    rw [← evol_neg_eq, ← evol_eq, hheis P hP]
    simp only [hF]
    have e2 : (-Complex.I) • V = -((-Complex.I) • P) + (-Complex.I) • H := by
      rw [← hV, smul_sub]; abel
    have e3 : (-Complex.I) • (evol P (-s) * V * evol P s)
        = evol P (-s) * ((-Complex.I) • V) * evol P s := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [e3, e2]
    have e4 : ∀ Z : Matrix n n ℂ, evol P (-s) * Z * evol P s * (evol P (-s) * evol H s)
        = evol P (-s) * Z * evol H s := by
      intro Z
      rw [mul_assoc (evol P (-s) * Z), ← mul_assoc (evol P s), evol_mul_neg, one_mul]
    rw [e4, mul_add, add_mul]
    simp only [mul_assoc]
  have hGd : ∀ s, HasDerivAt Gi (-(Gi s * ((-Complex.I) • heis Q s V))) s := by
    intro s
    have e : Gi = fun u : ℝ => exp (u • (-((-Complex.I) • S))) * exp (u • ((-Complex.I) • Q)) := by
      funext u
      simp only [hGi]
      rw [evol_neg_eq, evol_eq]
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-((-Complex.I) • S)) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • Q) s
    have h3 := (h1.mul h2).congr_of_eventuallyEq (f₁ := Gi)
      (Filter.Eventually.of_forall (fun u => congrFun e u))
    refine h3.congr_deriv ?_
    rw [← evol_neg_eq, ← evol_eq, hheis Q hQ]
    simp only [hGi]
    have e2 : (-Complex.I) • V = -((-Complex.I) • Q) - (-((-Complex.I) • S)) := by
      rw [hVdef, smul_sub]; abel
    have e3 : (-Complex.I) • (evol Q (-s) * V * evol Q s)
        = evol Q (-s) * ((-Complex.I) • V) * evol Q s := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [e3, e2]
    have e4 : ∀ Z : Matrix n n ℂ, evol S (-s) * evol Q s * (evol Q (-s) * Z * evol Q s)
        = evol S (-s) * Z * evol Q s := by
      intro Z
      rw [mul_assoc (evol S (-s)), mul_assoc (evol Q (-s)), ← mul_assoc (evol Q s),
        evol_mul_neg, one_mul, ← mul_assoc]
    rw [e4]
    generalize (-Complex.I) • Q = q
    generalize (-Complex.I) • S = u
    rw [mul_sub, sub_mul, mul_neg, mul_neg, neg_mul, neg_mul]
    simp only [mul_assoc]
    abel
  have hFu : ∀ s, F s ∈ unitary (Matrix n n ℂ) := fun s =>
    mul_mem (evol_unitary P hP _) (evol_unitary H hH _)
  have hGu : ∀ s, Gi s ∈ unitary (Matrix n n ℂ) := fun s =>
    mul_mem (evol_unitary S hS _) (evol_unitary Q hQ _)
  set E : ℝ → Matrix n n ℂ := fun s => Gi s * F s with hE
  have hEd : ∀ s, HasDerivAt E
      (Gi s * ((-Complex.I) • (heis P s V - heis Q s V)) * F s) s := by
    intro s
    refine ((hGd s).mul (hFd s)).congr_deriv ?_
    rw [smul_sub, mul_sub, sub_mul, neg_mul, mul_assoc (Gi s) ((-Complex.I) • heis P s V)]
    abel
  have hmv : ‖E t - E 0‖ ≤ ε * ‖t - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (-1 : ℝ) 1)
      (fun s _ => (hEd s).hasDerivWithinAt) (fun s hs => ?_) (convex_Icc _ _) (by simp) ?_
    · rw [CStarRing.norm_mul_mem_unitary _ (hFu s), CStarRing.norm_mem_unitary_mul _ (hGu s),
        norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hb s (abs_le.2 hs)
    · exact abs_le.1 ht
  have hE0 : E 0 = 1 := by simp [hE, hF, hGi, evol_zero_time]
  rw [hE0, sub_zero] at hmv
  have hmv' : ‖E t - 1‖ ≤ ε := by
    refine hmv.trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right hε ht
  set G : Matrix n n ℂ := evol Q (-t) * evol S t with hG
  have hGGi : G * Gi t = 1 := by
    simp only [hG, hGi]
    rw [mul_assoc, ← mul_assoc (evol S t), evol_mul_neg, one_mul, evol_neg_mul]
  have e1 : evol H t - evol P t * evol Q (-t) * evol S t = evol P t * (G * (E t - 1)) := by
    have e2 : G * E t = F t := by
      simp only [hE]
      rw [← mul_assoc, hGGi, one_mul]
    rw [mul_sub, e2, mul_one, mul_sub]
    simp only [hF, hG]
    rw [← mul_assoc, evol_mul_neg, one_mul, ← mul_assoc]
  have hGuu : G ∈ unitary (Matrix n n ℂ) :=
    mul_mem (evol_unitary Q hQ _) (evol_unitary S hS _)
  rw [e1, CStarRing.norm_mem_unitary_mul _ (evol_unitary P hP _),
    CStarRing.norm_mem_unitary_mul _ hGuu]
  exact hmv'

end Mat

/-! ### Supports -/

section Supp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma commute_of_disjoint (S T : Set ι) (hST : Disjoint S T)
    (A B : Matrix (ι → Bool) (ι → Bool) ℂ) (hA : SupportedOn S A) (hB : SupportedOn T B) :
    A * B = B * A := by
  classical
  have key : ∀ (S T : Set ι), Disjoint S T → ∀ (A B : Matrix (ι → Bool) (ι → Bool) ℂ),
      SupportedOn S A → SupportedOn T B → ∀ x y,
      (∀ i, i ∉ S → i ∉ T → x i = y i) →
      (A * B) x y = A x (fun i => if i ∈ S then y i else x i)
        * B (fun i => if i ∈ S then y i else x i) y := by
    intro S T hST A B hA hB x y hxy
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single
    · intro z _ hz
      by_contra hne
      apply hz
      funext i
      have h1 : i ∉ S → x i = z i := by
        intro hi
        by_contra hc
        exact hne (by rw [hA.1 x z ⟨i, hi, hc⟩, zero_mul])
      have h2 : i ∉ T → z i = y i := by
        intro hi
        by_contra hc
        exact hne (by rw [hB.1 z y ⟨i, hi, hc⟩, mul_zero])
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        exact h2 (Set.disjoint_left.1 hST hi)
      · rw [if_neg hi]
        exact (h1 hi).symm
    · simp
  ext x y
  by_cases hxy : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [key S T hST A B hA hB x y hxy,
      key T S hST.symm B A hB hA x y (fun i h1 h2 => hxy i h2 h1)]
    rw [mul_comm (B x _)]
    congr 1
    · apply hA.2
      · intro i hi
        simp [hi]
      · intro i hi
        by_cases hiT : i ∈ T
        · simp [hiT]
        · simp [hiT, hxy i hi hiT]
      · intro i hi
        have hiT : i ∉ T := Set.disjoint_left.1 hST hi
        simp [hi, hiT]
    · apply hB.2
      · intro i hi
        by_cases hiS : i ∈ S
        · simp [hiS]
        · simp [hiS, hxy i hiS hi]
      · intro i hi
        simp [hi]
      · intro i hi
        have hiS : i ∉ S := Set.disjoint_right.1 hST hi
        simp [hi, hiS]
  · push Not at hxy
    obtain ⟨i, hiS, hiT, hne⟩ := hxy
    have z1 : ∀ (S T : Set ι) (A B : Matrix (ι → Bool) (ι → Bool) ℂ), SupportedOn S A →
        SupportedOn T B → i ∉ S → i ∉ T → (A * B) x y = 0 := by
      intro S T A B hA hB hiS hiT
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases h1 : x i = z i
      · rw [hB.1 z y ⟨i, hiT, by rw [← h1]; exact hne⟩, mul_zero]
      · rw [hA.1 x z ⟨i, hiS, h1⟩, zero_mul]
    rw [z1 S T A B hA hB hiS hiT, z1 T S B A hB hA hiT hiS]

end Supp

/-! ### The Hamiltonian -/

section Ham

variable {D q : ℕ} {L : Fin D → ℕ}

lemma isHerm_HamOn {R : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R 1 h) (Y : Finset (Site L)) : (HamOn h Y).IsHermitian := by
  unfold Matrix.IsHermitian HamOn
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun Z _ => (hh.1 Z).eq)

lemma HamOn_ite (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (Y : Finset (Site L)) : HamOn h Y = ∑ Z, if Z ⊆ Y then h Z else 0 := by
  unfold HamOn
  rw [Finset.sum_filter]

lemma HamOn_empty {R : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R 1 h) : HamOn h ∅ = 0 := by
  unfold HamOn
  apply Finset.sum_eq_zero
  intro Z hZ
  rw [Finset.mem_filter, Finset.subset_empty] at hZ
  by_contra c
  have := (hh.2.2.1 Z c).1
  rw [hZ.2] at this
  exact Finset.not_nonempty_empty this

lemma HamOn_commute {R : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R 1 h) (S T : Finset (Site L)) (hST : Disjoint S T) :
    Commute (HamOn h S) (HamOn h T) := by
  unfold HamOn
  refine Commute.sum_left _ _ _ (fun Z hZ => Commute.sum_right _ _ _ (fun W hW => ?_))
  rw [Finset.mem_filter] at hZ hW
  refine commute_of_disjoint (qubitsOf q Z) (qubitsOf q W) ?_ _ _ (hh.2.1 Z) (hh.2.1 W)
  exact Set.disjoint_left.2 (fun _ h1 h2 =>
    Finset.disjoint_left.1 (Disjoint.mono hZ.2 hW.2 hST) h1 h2)

lemma l1dist_triangle (x y z : Site L) : l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  omega

lemma l1dist_comm (x y : Site L) : l1dist x y = l1dist y x := by
  unfold l1dist
  apply Finset.sum_congr rfl
  intro j _
  omega

lemma l1dist_le_diam {Z : Finset (Site L)} {x y : Site L} (hx : x ∈ Z) (hy : y ∈ Z) :
    l1dist x y ≤ diam Z := by
  unfold diam
  exact le_trans (Finset.le_sup (f := fun y => l1dist x y) hy)
    (Finset.le_sup (f := fun x => Z.sup fun y => l1dist x y) hx)

lemma coord_le_l1dist (x y : Site L) (j : Fin D) :
    Int.natAbs ((x j : ℤ) - (y j : ℤ)) ≤ l1dist x y := by
  unfold l1dist
  exact Finset.single_le_sum (f := fun i => Int.natAbs ((x i : ℤ) - (y i : ℤ)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- The bound on the size of an interaction support. -/
noncomputable def nuB (D : ℕ) (R : ℝ) : ℕ := (2 * ⌊max 1 R⌋₊ + 1) ^ D

lemma card_le_nuB {R : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R 1 h) (Z : Finset (Site L)) (hZ : h Z ≠ 0) : Z.card ≤ nuB D R := by
  obtain ⟨⟨x, hx⟩, hd⟩ := hh.2.2.1 Z hZ
  set r := ⌊max 1 R⌋₊ with hr
  have hdr : diam Z ≤ r := Nat.le_floor (hd.trans (le_max_right _ _))
  let T : Finset (Fin D → ℤ) :=
    Fintype.piFinset (fun j => Finset.Icc ((x j : ℤ) - r) ((x j : ℤ) + r))
  have hT : T.card = nuB D R := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc]
    have : ∀ j : Fin D, ((x j : ℤ) + r + 1 - ((x j : ℤ) - r)).toNat = 2 * r + 1 := by
      intro j; omega
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun y j => (y j : ℤ)) ?_ ?_
  · intro y hy
    have h1 : l1dist x y ≤ r := (l1dist_le_diam hx hy).trans hdr
    refine Fintype.mem_piFinset.2 (fun j => Finset.mem_Icc.2 ?_)
    have := (coord_le_l1dist x y j).trans h1
    dsimp only
    omega
  · intro y _ y' _ he
    funext j
    have := congrFun he j
    dsimp only at this
    exact Fin.ext (by exact_mod_cast this)

lemma str_sum {R : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R 1 h) (P : Finset (Site L)) :
    ∑ Z, (if Disjoint Z P then 0 else ‖h Z‖) ≤ (P.card : ℝ) := by
  calc ∑ Z, (if Disjoint Z P then 0 else ‖h Z‖)
      ≤ ∑ Z, ∑ x ∈ P, (if x ∈ Z then ‖h Z‖ else 0) := by
        apply Finset.sum_le_sum
        intro Z _
        have hn : ∀ x ∈ P, (0:ℝ) ≤ (if x ∈ Z then ‖h Z‖ else 0) := by
          intro x _; split_ifs <;> simp
        split_ifs with hd
        · exact Finset.sum_nonneg hn
        · obtain ⟨x, hxZ, hxP⟩ := Finset.not_disjoint_iff.1 hd
          have := Finset.single_le_sum hn hxP
          rwa [if_pos hxZ] at this
    _ = ∑ x ∈ P, ∑ Z ∈ Finset.univ.filter (fun Z : Finset (Site L) => x ∈ Z), ‖h Z‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => (Finset.sum_filter _ _).symm)
    _ ≤ ∑ _x ∈ P, (1:ℝ) := Finset.sum_le_sum (fun x _ => hh.2.2.2 x)
    _ = (P.card : ℝ) := by simp

/-- The constant of one splitting step. -/
noncomputable def Kc (D : ℕ) (R : ℝ) : ℝ :=
  (nuB D R : ℝ) * Real.exp (2 * (nuB D R : ℝ) * Real.exp (max 1 R)) * Real.exp (max 1 R)

lemma Kc_nonneg (D : ℕ) (R : ℝ) : 0 ≤ Kc D R := by
  unfold Kc
  positivity

/-- One splitting step (Haah-Hastings-Kothari-Low). -/
lemma split (hD : 1 ≤ D) (hq : 1 ≤ q) {R : ℝ}
    {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R 1 h) (A B C Ω : Finset (Site L)) (hΩ : Ω = A ∪ B ∪ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (w : ℕ) (hw : max 1 R < (w : ℝ))
    (hsep : ∀ a ∈ A, ∀ c ∈ C, w ≤ l1dist a c) (t : ℝ) (ht : |t| ≤ 1) :
    ‖evol (HamOn h Ω) t - evol (HamOn h (A ∪ B)) t * evol (HamOn h B) (-t)
        * evol (HamOn h (B ∪ C)) t‖ ≤ Kc D R * (Ω.card : ℝ) * Real.exp (-(w : ℝ)) := by
  set M := max 1 R with hM
  have hcross : ∀ Z : Finset (Site L), h Z ≠ 0 → Z ⊆ Ω → Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C := by
    intro Z hZ hZΩ
    by_contra c
    rw [not_or] at c
    obtain ⟨z1, hz1, hn1⟩ := Finset.not_subset.1 c.1
    obtain ⟨z2, hz2, hn2⟩ := Finset.not_subset.1 c.2
    have m1 := hZΩ hz1
    have m2 := hZΩ hz2
    rw [hΩ] at m1 m2
    simp only [Finset.mem_union, not_or] at m1 m2 hn1 hn2
    have c1 : z1 ∈ C := by tauto
    have a2 : z2 ∈ A := by tauto
    have h1 := hsep z2 a2 z1 c1
    have h2 : (l1dist z2 z1 : ℝ) ≤ M := by
      have h3 : (l1dist z2 z1 : ℝ) ≤ (diam Z : ℝ) := by exact_mod_cast l1dist_le_diam hz2 hz1
      exact h3.trans ((hh.2.2.1 Z hZ).2.trans (le_max_right _ _))
    have h4 : (w : ℝ) ≤ (l1dist z2 z1 : ℝ) := by exact_mod_cast h1
    linarith
  have hV : HamOn h Ω - HamOn h (A ∪ B) = HamOn h (B ∪ C) - HamOn h B := by
    simp only [HamOn_ite, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases hZ : h Z = 0
    · simp [hZ]
    have s1 : A ∪ B ⊆ Ω := by rw [hΩ]; exact Finset.subset_union_left
    have s2 : B ∪ C ⊆ Ω := by
      rw [hΩ, Finset.union_assoc]; exact Finset.subset_union_right
    have s3 : Z ⊆ A ∪ B → Z ⊆ B ∪ C → Z ⊆ B := by
      intro h1 h2 z hz
      have a1 := h1 hz
      have a2 := h2 hz
      rw [Finset.mem_union] at a1 a2
      rcases a1 with a1 | a1
      · rcases a2 with a2 | a2
        · exact a2
        · exact absurd a2 (Finset.disjoint_left.1 hAC a1)
      · exact a1
    have s4 : Z ⊆ B → Z ⊆ A ∪ B := fun hb => hb.trans Finset.subset_union_right
    have s5 : Z ⊆ B → Z ⊆ B ∪ C := fun hb => hb.trans Finset.subset_union_left
    by_cases h1 : Z ⊆ A ∪ B
    · by_cases h2 : Z ⊆ B ∪ C
      · have h3 := s3 h1 h2
        rw [if_pos (h1.trans s1), if_pos h1, if_pos h2, if_pos h3]
      · have h3 : ¬ Z ⊆ B := fun c => h2 (s5 c)
        rw [if_pos (h1.trans s1), if_pos h1, if_neg h2, if_neg h3]
        simp
    · have h3 : ¬ Z ⊆ B := fun c => h1 (s4 c)
      by_cases h2 : Z ⊆ B ∪ C
      · rw [if_pos (h2.trans s2), if_neg h1, if_pos h2, if_neg h3]
      · have h4 : ¬ Z ⊆ Ω := fun c => (hcross Z hZ c).elim h1 h2
        rw [if_neg h4, if_neg h1, if_neg h2, if_neg h3]
  refine compare _ _ _ _ (isHerm_HamOn hh _) (isHerm_HamOn hh _) (isHerm_HamOn hh _)
    (isHerm_HamOn hh _) hV t _ ht ?_ ?_
  · have := Kc_nonneg D R
    positivity
  intro s hs
  set T : Finset (Finset (Site L)) :=
    Finset.univ.filter (fun Z : Finset (Site L) => Z ⊆ B ∪ C ∧ ¬ Z ⊆ B) with hT
  have hVs : HamOn h (B ∪ C) - HamOn h B = ∑ Z ∈ T, h Z := by
    rw [hT, Finset.sum_filter, HamOn_ite, HamOn_ite, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases h1 : Z ⊆ B
    · have h2 : Z ⊆ B ∪ C := h1.trans Finset.subset_union_left
      simp [h1, h2]
    · simp [h1]
  have hheis : ∀ G : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ,
      heis G s (∑ Z ∈ T, h Z) = ∑ Z ∈ T, heis G s (h Z) := by
    intro G
    unfold heis
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hVs, hheis, hheis, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ Z ∈ T, ‖heis (HamOn h (A ∪ B)) s (h Z) - heis (HamOn h B) s (h Z)‖
      ≤ Kc D R * Real.exp (-(w : ℝ)) * (if Disjoint Z Ω then 0 else ‖h Z‖) := by
    intro Z hZT
    rw [hT, Finset.mem_filter] at hZT
    obtain ⟨_, hZBC, hZB⟩ := hZT
    have hnn : 0 ≤ Kc D R * Real.exp (-(w : ℝ)) * (if Disjoint Z Ω then 0 else ‖h Z‖) := by
      have := Kc_nonneg D R
      split_ifs <;> positivity
    by_cases hZ : h Z = 0
    · have : ∀ G : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, heis G s 0 = 0 := by
        intro G; unfold heis; rw [mul_zero, zero_mul]
      have e1 : ∀ G : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, heis G s (h Z) = 0 := by
        intro G; rw [hZ]; exact this G
      rw [e1, e1, sub_self, norm_zero]
      exact hnn
    have hZne : Z.Nonempty := (hh.2.2.1 Z hZ).1
    have hZΩ : ¬ Disjoint Z Ω := by
      obtain ⟨z, hz⟩ := hZne
      refine Finset.not_disjoint_iff.2 ⟨z, hz, ?_⟩
      have := hZBC hz
      rw [hΩ]
      rw [Finset.mem_union] at this
      simp only [Finset.mem_union]
      tauto
    rw [if_neg hZΩ]
    set h' : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
      fun W => if W ⊆ A ∪ B then h W else 0 with hh'
    have hloc : IsLocalHam R 1 h' := by
      refine ⟨fun W => ?_, fun W => ?_, fun W hW => ?_, fun x => ?_⟩
      · simp only [hh']
        split_ifs
        · exact hh.1 W
        · exact Matrix.isHermitian_zero
      · simp only [hh']
        split_ifs
        · exact hh.2.1 W
        · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
      · simp only [hh'] at hW
        split_ifs at hW
        · exact hh.2.2.1 W hW
        · exact absurd rfl hW
      · refine le_trans (Finset.sum_le_sum (fun W _ => ?_)) (hh.2.2.2 x)
        simp only [hh']
        split_ifs
        · exact le_rfl
        · simp
    have hHam : Ham h' = HamOn h (A ∪ B) := by
      rw [HamOn_ite]
      rfl
    have hdisjA : Disjoint (B ∪ C) A := by
      rw [Finset.disjoint_union_left]
      exact ⟨hAB.symm, hAC.symm⟩
    have hZA : Z ⊆ Aᶜ := fun z hz =>
      Finset.mem_compl.2 (Finset.disjoint_left.1 hdisjA (hZBC hz))
    have hHamOn : HamOn h' Aᶜ = HamOn h B := by
      rw [HamOn_ite, HamOn_ite]
      apply Finset.sum_congr rfl
      intro W _
      simp only [hh']
      rw [← ite_and]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩ y hy
        have a1 := h1 hy
        have a2 := h2 hy
        rw [Finset.mem_compl] at a1
        rw [Finset.mem_union] at a2
        tauto
      · intro hW
        refine ⟨fun y hy => ?_, hW.trans Finset.subset_union_right⟩
        exact Finset.mem_compl.2 (Finset.disjoint_right.1 hAB (hW hy))
    have hν : (1:ℝ) ≤ (nuB D R : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hνZ : ∀ W, h' W ≠ 0 → (W.card : ℝ) ≤ (nuB D R : ℝ) := by
      intro W hW
      exact_mod_cast card_le_nuB hloc W hW
    have key := OptLocalHamSim.lemma_27 hD hq L R h' hloc (nuB D R : ℝ) hν hνZ Z Aᶜ hZne hZA
      (h Z) (hh.2.1 Z) s hs 1 one_pos
    rw [hHam, hHamOn, compl_compl] at key
    by_cases hA : A = ∅
    · have : Aᶜ = Finset.univ := by rw [hA, Finset.compl_empty]
      rw [key.1 this, norm_zero]
      have := Kc_nonneg D R
      positivity
    have hAc : Aᶜ ≠ Finset.univ := by
      intro c
      apply hA
      rwa [← compl_compl A, Finset.compl_eq_empty_iff]
    have key2 := key.2 hAc
    refine (key2.1.trans key2.2).trans ?_
    rw [← hM, one_mul, one_mul]
    have hdist : (w : ℝ) - M ≤ (setDist Z A : ℝ) := by
      have hne : (Z ×ˢ A).Nonempty := hZne.product (Finset.nonempty_iff_ne_empty.2 hA)
      unfold setDist
      rw [dif_pos hne]
      obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hne (fun p => l1dist p.1 p.2)
      rw [hpe]
      rw [Finset.mem_product] at hp
      obtain ⟨c, hcZ, hcB⟩ := Finset.not_subset.1 hZB
      have hcC : c ∈ C := by
        have := hZBC hcZ
        rw [Finset.mem_union] at this
        tauto
      have h1 := hsep p.2 hp.2 c hcC
      have h2 := l1dist_triangle p.2 p.1 c
      have h3 : (l1dist p.1 c : ℝ) ≤ M := by
        have h4 : (l1dist p.1 c : ℝ) ≤ (diam Z : ℝ) := by exact_mod_cast l1dist_le_diam hp.1 hcZ
        exact h4.trans ((hh.2.2.1 Z hZ).2.trans (le_max_right _ _))
      have h5 : (w : ℝ) ≤ (l1dist p.2 p.1 : ℝ) + (l1dist p.1 c : ℝ) := by
        exact_mod_cast h1.trans h2
      rw [l1dist_comm p.2 p.1] at h5
      linarith
    have hexp : Real.exp (-(setDist Z A : ℝ)) ≤ Real.exp M * Real.exp (-(w : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hcard : (Z.card : ℝ) ≤ (nuB D R : ℝ) := by exact_mod_cast card_le_nuB hh Z hZ
    unfold Kc
    rw [← hM]
    calc Real.exp (2 * (nuB D R : ℝ) * Real.exp M) * (Z.card : ℝ) * ‖h Z‖
          * Real.exp (-(setDist Z A : ℝ))
        ≤ Real.exp (2 * (nuB D R : ℝ) * Real.exp M) * (nuB D R : ℝ) * ‖h Z‖
          * (Real.exp M * Real.exp (-(w : ℝ))) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ Z ∈ T, (if Disjoint Z Ω then 0 else ‖h Z‖) ≤ (Ω.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun Z _ _ => ?_)) (str_sum hh Ω)
    split_ifs <;> simp
  have h2 : 0 ≤ Kc D R * Real.exp (-(w : ℝ)) := mul_nonneg (Kc_nonneg D R) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
  ring

/-! ### Layer unitaries -/

variable {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {R : ℝ}

/-- The union of the boxes of a list. -/
def un (L : Fin D → ℕ) (l : List SBox) : Finset (Site L) :=
  Finset.univ.filter fun x => ∃ Y ∈ l, x ∈ boxOf L Y.1

lemma mem_un (l : List SBox) (x : Site L) : x ∈ un L l ↔ ∃ Y ∈ l, x ∈ boxOf L Y.1 := by
  simp [un]

lemma lu_cons (Y : SBox) (l : List SBox) (t : ℝ) :
    layerUnitary L h (Y :: l) t =
      evol (HamOn h (boxOf L Y.1)) (signOf Y.2 * t) * layerUnitary L h l t := by
  unfold layerUnitary
  rw [List.map_cons, List.prod_cons]

lemma lu_nil (t : ℝ) : layerUnitary L h [] t = 1 := by
  unfold layerUnitary
  simp

lemma lu_append (l l' : List SBox) (t : ℝ) :
    layerUnitary L h (l ++ l') t = layerUnitary L h l t * layerUnitary L h l' t := by
  unfold layerUnitary
  rw [List.map_append, List.prod_append]

lemma lu_unitary (hh : IsLocalHam R 1 h) (l : List SBox) (t : ℝ) :
    layerUnitary L h l t ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := by
  induction l with
  | nil => rw [lu_nil]; exact one_mem _
  | cons Y l ih =>
    rw [lu_cons]
    exact mul_mem (evol_unitary _ (isHerm_HamOn hh _) _) ih

/-- A layer of mutually non-interacting boxes with the same sign is one evolution. -/
lemma lu_sep (hh : IsLocalHam R 1 h) (b : Bool) (t : ℝ) (l : List SBox)
    (hb : ∀ Y ∈ l, Y.2 = b)
    (hs : l.Pairwise fun Y Y' => ∀ x ∈ boxOf L Y.1, ∀ y ∈ boxOf L Y'.1,
      max 1 R < (l1dist x y : ℝ)) :
    layerUnitary L h l t = evol (HamOn h (un L l)) (signOf b * t) := by
  induction l with
  | nil =>
    have : un L ([] : List SBox) = ∅ := by
      ext x; simp [mem_un]
    rw [lu_nil, this, HamOn_empty hh, evol_zero_mat]
  | cons Y l ih =>
    rw [List.pairwise_cons] at hs
    rw [lu_cons, ih (fun Z hZ => hb Z (List.mem_cons_of_mem _ hZ)) hs.2,
      hb Y List.mem_cons_self]
    have hu : un L (Y :: l) = boxOf L Y.1 ∪ un L l := by
      ext x
      simp [mem_un]
    have hsep : ∀ x ∈ boxOf L Y.1, ∀ y ∈ un L l, max 1 R < (l1dist x y : ℝ) := by
      intro x hx y hy
      obtain ⟨Z, hZ, hyZ⟩ := (mem_un _ _).1 hy
      exact hs.1 Z hZ x hx y hyZ
    have hdis : Disjoint (boxOf L Y.1) (un L l) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have := hsep x hx x hx'
      have e : l1dist x x = 0 := by simp [l1dist]
      rw [e, Nat.cast_zero] at this
      have := le_max_left (1:ℝ) R
      linarith
    have hsum : HamOn h (boxOf L Y.1 ∪ un L l) =
        HamOn h (boxOf L Y.1) + HamOn h (un L l) := by
      simp only [HamOn_ite, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Z _
      by_cases hZ : h Z = 0
      · simp [hZ]
      obtain ⟨⟨z, hz⟩, hd⟩ := hh.2.2.1 Z hZ
      have hnot : Z ⊆ boxOf L Y.1 → ¬ Z ⊆ un L l := fun h1 h2 =>
        Finset.disjoint_left.1 hdis (h1 hz) (h2 hz)
      by_cases h1 : Z ⊆ boxOf L Y.1
      · rw [if_pos (h1.trans Finset.subset_union_left), if_pos h1, if_neg (hnot h1), add_zero]
      by_cases h2 : Z ⊆ un L l
      · rw [if_pos (h2.trans Finset.subset_union_right), if_neg h1, if_pos h2, zero_add]
      have h3 : ¬ Z ⊆ boxOf L Y.1 ∪ un L l := by
        intro c
        obtain ⟨z1, hz1, hn1⟩ := Finset.not_subset.1 h1
        obtain ⟨z2, hz2, hn2⟩ := Finset.not_subset.1 h2
        have m1 := c hz1
        have m2 := c hz2
        rw [Finset.mem_union] at m1 m2
        have c1 : z1 ∈ un L l := by tauto
        have a2 : z2 ∈ boxOf L Y.1 := by tauto
        have h4 := hsep z2 a2 z1 c1
        have h5 : (l1dist z2 z1 : ℝ) ≤ (diam Z : ℝ) := by exact_mod_cast l1dist_le_diam hz2 hz1
        have h6 := h5.trans (hd.trans (le_max_right 1 R))
        linarith
      rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
    rw [hu, hsum, evol_add _ _ (HamOn_commute hh _ _ hdis)]

/-! ### Cutting one box -/

lemma getD_setNth (l : List ℕ) (j v i : ℕ) (hj : j < l.length) :
    (setNth l j v).getD i 0 = if i = j then v else l.getD i 0 := by
  unfold setNth
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp
  · have h1 : i ≠ j := by omega
    rw [if_neg h1, List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hi),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]

lemma length_setNth (l : List ℕ) (j v : ℕ) : (setNth l j v).length = l.length := by
  simp [setNth]

/-- Membership in a sub-box, in terms of the relative coordinate. -/
lemma mem_sub (Y : SBox) (j : Fin D) (off len : ℕ) (b : Bool) (h1 : Y.1.1.length = D)
    (h2 : Y.1.2.length = D) (hfit : off + len ≤ Y.1.2.getD j 0) (x : Site L) :
    x ∈ boxOf L (sub Y j off len b).1 ↔
      x ∈ boxOf L Y.1 ∧ off ≤ (x j : ℕ) - Y.1.1.getD j 0 ∧
        (x j : ℕ) - Y.1.1.getD j 0 < off + len := by
  have j1 : (j : ℕ) < Y.1.1.length := by rw [h1]; exact j.2
  have j2 : (j : ℕ) < Y.1.2.length := by rw [h2]; exact j.2
  have hv : ∀ i : Fin D, ((i : ℕ) = (j : ℕ)) ↔ i = j := fun i => Fin.val_inj
  simp only [boxOf, sub, Finset.mem_filter, Finset.mem_univ, true_and, getD_setNth _ _ _ _ j1,
    getD_setNth _ _ _ _ j2, hv]
  constructor
  · intro hx
    have hj := hx j
    simp only [if_true] at hj
    refine ⟨fun i => ?_, by omega, by omega⟩
    by_cases hi : i = j
    · subst hi
      omega
    · simpa [hi] using hx i
  · rintro ⟨hx, a, c⟩ i
    by_cases hi : i = j
    · subst hi
      have := hx i
      simp only [if_true]
      omega
    · simpa [hi] using hx i

/-- Properties of the sub-boxes produced when side `j` of `Y` is cut. -/
structure Piece (L : Fin D → ℕ) (j : Fin D) (ℓ : ℕ) (Y Y' : SBox) : Prop where
  len1 : Y'.1.1.length = D
  len2 : Y'.1.2.length = D
  fit : ∀ i : Fin D, Y'.1.1.getD i 0 + Y'.1.2.getD i 0 ≤ L i
  other : ∀ i : Fin D, i ≠ j → Y'.1.2.getD i 0 = Y.1.2.getD i 0
  low : ℓ ≤ Y'.1.2.getD j 0
  high : Y'.1.2.getD j 0 ≤ 5 * ℓ
  sub : boxOf L Y'.1 ⊆ boxOf L Y.1

lemma piece_sub (Y : SBox) (j : Fin D) (ℓ off len : ℕ) (b : Bool) (h1 : Y.1.1.length = D)
    (h2 : Y.1.2.length = D) (hfitL : ∀ i : Fin D, Y.1.1.getD i 0 + Y.1.2.getD i 0 ≤ L i)
    (hfit : off + len ≤ Y.1.2.getD j 0) (hlo : ℓ ≤ len) (hhi : len ≤ 5 * ℓ) :
    Piece L j ℓ Y (sub Y j off len b) := by
  have j1 : (j : ℕ) < Y.1.1.length := by rw [h1]; exact j.2
  have j2 : (j : ℕ) < Y.1.2.length := by rw [h2]; exact j.2
  have hv : ∀ i : Fin D, ((i : ℕ) = (j : ℕ)) ↔ i = j := fun i => Fin.val_inj
  have e1 : ∀ i : Fin D, (Dev.Lem4.sub Y j off len b).1.1.getD i 0 =
      if i = j then Y.1.1.getD j 0 + off else Y.1.1.getD i 0 := by
    intro i
    simp only [Dev.Lem4.sub, getD_setNth _ _ _ _ j1, hv]
  have e2 : ∀ i : Fin D, (Dev.Lem4.sub Y j off len b).1.2.getD i 0 =
      if i = j then len else Y.1.2.getD i 0 := by
    intro i
    simp only [Dev.Lem4.sub, getD_setNth _ _ _ _ j2, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Dev.Lem4.sub, length_setNth, h1]
  · simp [Dev.Lem4.sub, length_setNth, h2]
  · intro i
    rw [e1, e2]
    split_ifs with hi
    · subst hi
      have := hfitL i
      omega
    · exact hfitL i
  · intro i hi
    rw [e2, if_neg hi]
  · rw [e2, if_pos rfl]; exact hlo
  · rw [e2, if_pos rfl]; exact hhi
  · intro x hx
    exact ((mem_sub Y j off len b h1 h2 hfit x).1 hx).1

section Arith

variable (s ℓ : ℕ)

lemma nbuf_spec (hℓ : 0 < ℓ) (hs : ℓ ≤ s) :
    2 * ℓ * nbuf s ℓ + ℓ ≤ s ∧ s < 2 * ℓ * nbuf s ℓ + 3 * ℓ := by
  unfold nbuf
  have h1 := Nat.div_add_mod (s - ℓ) (2 * ℓ)
  have h2 := Nat.mod_lt (s - ℓ) (show 0 < 2 * ℓ by omega)
  omega

lemma mul_step (ℓ i k : ℕ) (h : i < k) : 2 * ℓ * i + 2 * ℓ ≤ 2 * ℓ * k := by
  have := Nat.mul_le_mul_left (2 * ℓ) (show i + 1 ≤ k by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

lemma ext_bounds (hℓ : 0 < ℓ) (hs : ℓ ≤ s) (i : ℕ) (hi : i ≤ nbuf s ℓ) :
    elo ℓ i + ℓ ≤ ehi s ℓ i ∧ ehi s ℓ i ≤ elo ℓ i + 5 * ℓ ∧ ehi s ℓ i ≤ s := by
  have hn := nbuf_spec s ℓ hℓ hs
  unfold elo ehi
  by_cases h0 : i = 0
  · subst h0
    by_cases hm : 0 = nbuf s ℓ
    · rw [if_pos rfl, if_pos hm]
      rw [← hm] at hn
      omega
    · have := mul_step ℓ 0 (nbuf s ℓ) (by omega)
      rw [if_pos rfl, if_neg hm]
      omega
  · have h1 := mul_step ℓ 0 i (by omega)
    by_cases hm : i = nbuf s ℓ
    · rw [if_neg h0, if_pos hm]
      rw [← hm] at hn
      omega
    · have := mul_step ℓ i (nbuf s ℓ) (by omega)
      rw [if_neg h0, if_neg hm]
      omega

/-- Relative coordinate `p` lies in the `i`-th core. -/
def inCore (i p : ℕ) : Prop :=
  i ≤ nbuf s ℓ ∧ 2 * ℓ * i ≤ p ∧ (i < nbuf s ℓ → p < 2 * ℓ * i + ℓ)

/-- Relative coordinate `p` lies in a buffer. -/
def inBuf (p : ℕ) : Prop := ∃ k < nbuf s ℓ, 2 * ℓ * k + ℓ ≤ p ∧ p < 2 * ℓ * k + 2 * ℓ

lemma core_or_buf (hℓ : 0 < ℓ) (p : ℕ) :
    (∃ i, inCore s ℓ i p) ∨ inBuf s ℓ p := by
  have h1 := Nat.div_add_mod p (2 * ℓ)
  have h2 := Nat.mod_lt p (show 0 < 2 * ℓ by omega)
  by_cases hk : p / (2 * ℓ) < nbuf s ℓ
  · by_cases hr : p % (2 * ℓ) < ℓ
    · exact Or.inl ⟨p / (2 * ℓ), hk.le, by omega, fun _ => by omega⟩
    · exact Or.inr ⟨p / (2 * ℓ), hk, by omega, by omega⟩
  · refine Or.inl ⟨nbuf s ℓ, le_rfl, ?_, fun c => absurd c (lt_irrefl _)⟩
    have := Nat.mul_le_mul_left (2 * ℓ) (Nat.le_of_not_lt hk)
    omega

lemma core_not_buf (i p : ℕ) (hc : inCore s ℓ i p) : ¬ inBuf s ℓ p := by
  rintro ⟨k, hk, a, b⟩
  obtain ⟨hi, c1, c2⟩ := hc
  rcases lt_trichotomy i k with h | h | h
  · have := mul_step ℓ i k h
    have := c2 (by omega)
    omega
  · subst h
    have := c2 hk
    omega
  · have := mul_step ℓ k i h
    omega

lemma core_sep (i i' p p' : ℕ) (h : i < i') (hc : inCore s ℓ i p) (hc' : inCore s ℓ i' p') :
    p + ℓ ≤ p' := by
  obtain ⟨_, _, c2⟩ := hc
  obtain ⟨hi', d1, _⟩ := hc'
  have := mul_step ℓ i i' h
  have := c2 (by omega)
  omega

lemma ext_iff (hℓ : 0 < ℓ) (i p : ℕ) (hi : i ≤ nbuf s ℓ) (hp : p < s) :
    (elo ℓ i ≤ p ∧ p < ehi s ℓ i) ↔
      inCore s ℓ i p ∨ (i < nbuf s ℓ ∧ 2 * ℓ * i + ℓ ≤ p ∧ p < 2 * ℓ * i + 2 * ℓ) ∨
        (0 < i ∧ 2 * ℓ * i - ℓ ≤ p ∧ p < 2 * ℓ * i) := by
  unfold inCore elo ehi
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl]
    by_cases hm : 0 = nbuf s ℓ
    · rw [if_pos hm]
      omega
    · rw [if_neg hm]
      omega
  · have h1 := mul_step ℓ 0 i (by omega)
    rw [if_neg h0]
    by_cases hm : i = nbuf s ℓ
    · rw [if_pos hm]
      omega
    · rw [if_neg hm]
      omega

lemma union_ext (hℓ : 0 < ℓ) (par : ℕ) (hpar : par < 2) (p : ℕ) (hp : p < s) :
    (∃ i ≤ nbuf s ℓ, i % 2 = par ∧ elo ℓ i ≤ p ∧ p < ehi s ℓ i) ↔
      (∃ i, i % 2 = par ∧ inCore s ℓ i p) ∨ inBuf s ℓ p := by
  constructor
  · rintro ⟨i, hi, hip, hb⟩
    rcases (ext_iff s ℓ hℓ i p hi hp).1 hb with hc | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨i, hip, hc⟩
    · exact Or.inr ⟨i, h1, h2, h3⟩
    · refine Or.inr ⟨i - 1, by omega, ?_⟩
      have e : 2 * ℓ * i = 2 * ℓ * (i - 1) + 2 * ℓ := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
  · rintro (⟨i, hip, hc⟩ | ⟨k, hk, h1, h2⟩)
    · exact ⟨i, hc.1, hip, (ext_iff s ℓ hℓ i p hc.1 hp).2 (Or.inl hc)⟩
    · by_cases hkp : k % 2 = par
      · exact ⟨k, hk.le, hkp, (ext_iff s ℓ hℓ k p hk.le hp).2 (Or.inr (Or.inl ⟨hk, h1, h2⟩))⟩
      · refine ⟨k + 1, hk, by omega, (ext_iff s ℓ hℓ (k+1) p hk hp).2
          (Or.inr (Or.inr ⟨by omega, ?_⟩))⟩
        rw [Nat.mul_add, Nat.mul_one]
        omega

lemma ext_sep (hℓ : 0 < ℓ) (hs : ℓ ≤ s) (i i' : ℕ) (h : i + 2 ≤ i') (hi' : i' ≤ nbuf s ℓ) :
    ehi s ℓ i + ℓ ≤ elo ℓ i' := by
  unfold elo ehi
  rw [if_neg (by omega : i ≠ nbuf s ℓ), if_neg (by omega : i' ≠ 0)]
  have h1 := mul_step ℓ i (i+1) (by omega)
  have h2 := mul_step ℓ (i+1) i' (by omega)
  omega

end Arith

lemma pairwise_flatMap_range {β : Type} (P : β → β → Prop) (f : ℕ → List β) (n : ℕ)
    (h1 : ∀ i, (f i).Pairwise P)
    (h2 : ∀ i i', i < i' → i' < n → ∀ a ∈ f i, ∀ b ∈ f i', P a b) :
    ((List.range n).flatMap f).Pairwise P := by
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => h1 i, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i i' _ hi' hlt a ha b hb
  exact h2 i i' hlt (List.mem_range.1 hi') a ha b hb

lemma mem_coresOf (j ℓ p : ℕ) (Y Y' : SBox) :
    Y' ∈ coresOf j ℓ p Y ↔ ∃ i ≤ nbuf (Y.1.2.getD j 0) ℓ, i % 2 = p ∧
      Y' = sub Y j (elo ℓ i) (ehi (Y.1.2.getD j 0) ℓ i - elo ℓ i) Y.2 := by
  simp only [coresOf, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hi, hm⟩
    split_ifs at hm with hp
    · exact ⟨i, hi, hp, List.mem_singleton.1 hm⟩
    · exact absurd hm List.not_mem_nil
  · rintro ⟨i, hi, hp, e⟩
    exact ⟨i, hi, by rw [if_pos hp]; exact List.mem_singleton.2 e⟩

/-- The box `Y` with side `j` cut. -/
structure Cut (L : Fin D → ℕ) (j : Fin D) (ℓ : ℕ) (Y : SBox) : Prop where
  len1 : Y.1.1.length = D
  len2 : Y.1.2.length = D
  fit : ∀ i : Fin D, Y.1.1.getD i 0 + Y.1.2.getD i 0 ≤ L i
  long : ℓ ≤ Y.1.2.getD j 0

variable {j : Fin D} {ℓ : ℕ} {Y : SBox}

lemma cores_piece (hc : Cut L j ℓ Y) (hℓ : 0 < ℓ) (p : ℕ) :
    ∀ Y' ∈ coresOf j ℓ p Y, Piece L j ℓ Y Y' ∧ Y'.2 = Y.2 := by
  intro Y' hY'
  obtain ⟨i, hi, _, rfl⟩ := (mem_coresOf _ _ _ _ _).1 hY'
  have hb := ext_bounds _ ℓ hℓ hc.long i hi
  exact ⟨piece_sub Y j ℓ _ _ _ hc.len1 hc.len2 hc.fit (by omega) (by omega) (by omega), rfl⟩

lemma bufs_piece (hc : Cut L j ℓ Y) (hℓ : 0 < ℓ) :
    ∀ Y' ∈ bufsOf j ℓ Y, Piece L j ℓ Y Y' ∧ Y'.2 = !Y.2 := by
  intro Y' hY'
  simp only [bufsOf, List.mem_map, List.mem_range] at hY'
  obtain ⟨k, hk, rfl⟩ := hY'
  have hn := nbuf_spec _ ℓ hℓ hc.long
  have := mul_step ℓ k _ hk
  exact ⟨piece_sub Y j ℓ _ _ _ hc.len1 hc.len2 hc.fit (by omega) le_rfl (by omega), rfl⟩

/-- Membership of a site of `Y` in the cores of parity `p`. -/
lemma mem_un_cores (hc : Cut L j ℓ Y) (hℓ : 0 < ℓ) (p : ℕ) (hp : p < 2) (x : Site L) :
    x ∈ un L (coresOf j ℓ p Y) ↔ x ∈ boxOf L Y.1 ∧
      ((∃ i, i % 2 = p ∧ inCore (Y.1.2.getD j 0) ℓ i ((x j : ℕ) - Y.1.1.getD j 0)) ∨
        inBuf (Y.1.2.getD j 0) ℓ ((x j : ℕ) - Y.1.1.getD j 0)) := by
  have hrel : x ∈ boxOf L Y.1 → (x j : ℕ) - Y.1.1.getD j 0 < Y.1.2.getD j 0 := by
    intro hx
    simp only [boxOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := hx j
    have := hc.long
    omega
  have hm : ∀ i ≤ nbuf (Y.1.2.getD j 0) ℓ,
      (x ∈ boxOf L (sub Y j (elo ℓ i) (ehi (Y.1.2.getD j 0) ℓ i - elo ℓ i) Y.2).1 ↔
        x ∈ boxOf L Y.1 ∧ elo ℓ i ≤ (x j : ℕ) - Y.1.1.getD j 0 ∧
          (x j : ℕ) - Y.1.1.getD j 0 < ehi (Y.1.2.getD j 0) ℓ i) := by
    intro i hi
    have hb := ext_bounds _ ℓ hℓ hc.long i hi
    rw [mem_sub Y j _ _ _ hc.len1 hc.len2 (by omega)]
    have e : elo ℓ i + (ehi (Y.1.2.getD j 0) ℓ i - elo ℓ i) = ehi (Y.1.2.getD j 0) ℓ i := by omega
    rw [e]
  rw [mem_un]
  constructor
  · rintro ⟨Y', hY', hx⟩
    obtain ⟨i, hi, hip, rfl⟩ := (mem_coresOf _ _ _ _ _).1 hY'
    obtain ⟨hxY, h1⟩ := (hm i hi).1 hx
    exact ⟨hxY, (union_ext _ ℓ hℓ p hp _ (hrel hxY)).1 ⟨i, hi, hip, h1⟩⟩
  · rintro ⟨hxY, h1⟩
    obtain ⟨i, hi, hip, h2⟩ := (union_ext _ ℓ hℓ p hp _ (hrel hxY)).2 h1
    exact ⟨_, (mem_coresOf _ _ _ _ _).2 ⟨i, hi, hip, rfl⟩, (hm i hi).2 ⟨hxY, h2⟩⟩

lemma mem_un_bufs (hc : Cut L j ℓ Y) (hℓ : 0 < ℓ) (x : Site L) :
    x ∈ un L (bufsOf j ℓ Y) ↔ x ∈ boxOf L Y.1 ∧
      inBuf (Y.1.2.getD j 0) ℓ ((x j : ℕ) - Y.1.1.getD j 0) := by
  have hn := nbuf_spec _ ℓ hℓ hc.long
  have hm : ∀ k < nbuf (Y.1.2.getD j 0) ℓ,
      (x ∈ boxOf L (sub Y j (2 * ℓ * k + ℓ) ℓ (!Y.2)).1 ↔
        x ∈ boxOf L Y.1 ∧ 2 * ℓ * k + ℓ ≤ (x j : ℕ) - Y.1.1.getD j 0 ∧
          (x j : ℕ) - Y.1.1.getD j 0 < 2 * ℓ * k + 2 * ℓ) := by
    intro k hk
    have := mul_step ℓ k _ hk
    rw [mem_sub Y j _ _ _ hc.len1 hc.len2 (by omega)]
    have e : 2 * ℓ * k + ℓ + ℓ = 2 * ℓ * k + 2 * ℓ := by omega
    rw [e]
  rw [mem_un]
  simp only [bufsOf, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨Y', ⟨k, hk, rfl⟩, hx⟩
    obtain ⟨hxY, h1⟩ := (hm k hk).1 hx
    exact ⟨hxY, k, hk, h1⟩
  · rintro ⟨hxY, k, hk, h1⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (hm k hk).2 ⟨hxY, h1⟩⟩

lemma cores_sep (hc : Cut L j ℓ Y) (hℓ : 0 < ℓ) (p : ℕ) :
    (coresOf j ℓ p Y).Pairwise fun a b => ∀ x ∈ boxOf L a.1, ∀ y ∈ boxOf L b.1,
      ℓ ≤ l1dist x y := by
  unfold coresOf
  apply pairwise_flatMap_range
  · intro i
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  · intro i i' hlt hi' a ha b hb x hx y hy
    split_ifs at ha with hip
    case neg => exact absurd ha List.not_mem_nil
    split_ifs at hb with hip'
    case neg => exact absurd hb List.not_mem_nil
    rw [List.mem_singleton] at ha hb
    subst ha hb
    have hi'n : i' ≤ nbuf (Y.1.2.getD j 0) ℓ := by omega
    have b1 := ext_bounds _ ℓ hℓ hc.long i (by omega)
    have b2 := ext_bounds _ ℓ hℓ hc.long i' hi'n
    rw [mem_sub Y j _ _ _ hc.len1 hc.len2 (by omega)] at hx hy
    have hsp := ext_sep _ ℓ hℓ hc.long i i' (by omega) hi'n
    have := coord_le_l1dist x y j
    omega

lemma bufs_sep (hc : Cut L j ℓ Y) (hℓ : 0 < ℓ) :
    (bufsOf j ℓ Y).Pairwise fun a b => ∀ x ∈ boxOf L a.1, ∀ y ∈ boxOf L b.1,
      ℓ ≤ l1dist x y := by
  unfold bufsOf
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro k k' _ hk' hlt x hx y hy
  rw [List.mem_range] at hk'
  have hn := nbuf_spec _ ℓ hℓ hc.long
  have h1 := mul_step ℓ k k' hlt
  have h2 := mul_step ℓ k' _ hk'
  rw [mem_sub Y j _ _ _ hc.len1 hc.len2 (by omega)] at hx hy
  have := coord_le_l1dist x y j
  omega

lemma disj_of_sep (hℓ : 0 < ℓ) (l : List SBox)
    (hs : l.Pairwise fun a b => ∀ x ∈ boxOf L a.1, ∀ y ∈ boxOf L b.1, ℓ ≤ l1dist x y) :
    l.Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1) := by
  refine hs.imp ?_
  intro a b hab
  rw [Finset.disjoint_left]
  intro x hx hx'
  have := hab x hx x hx'
  have e : l1dist x x = 0 := by simp [l1dist]
  omega

lemma abs_signOf_mul (b : Bool) (t : ℝ) : |signOf b * t| = |t| := by
  cases b <;> simp [signOf]

lemma cut_error (hD : 1 ≤ D) (hq : 1 ≤ q) (hh : IsLocalHam R 1 h) (hc : Cut L j ℓ Y)
    (hℓ : max 1 R < (ℓ : ℝ)) (t : ℝ) (ht : |t| ≤ 1) :
    ‖layerUnitary L h [Y] t - layerUnitary L h (coresOf j ℓ 0 Y) t
        * layerUnitary L h (bufsOf j ℓ Y) t * layerUnitary L h (coresOf j ℓ 1 Y) t‖
      ≤ Kc D R * ((boxOf L Y.1).card : ℝ) * Real.exp (-(ℓ : ℝ)) := by
  have hℓ0 : 0 < ℓ := by
    have : (0:ℝ) < (ℓ : ℝ) := lt_trans (lt_of_lt_of_le one_pos (le_max_left _ _)) hℓ
    exact_mod_cast this
  have conv : ∀ l : List SBox,
      (l.Pairwise fun a b => ∀ x ∈ boxOf L a.1, ∀ y ∈ boxOf L b.1, ℓ ≤ l1dist x y) →
      l.Pairwise fun a b => ∀ x ∈ boxOf L a.1, ∀ y ∈ boxOf L b.1,
        max 1 R < (l1dist x y : ℝ) := by
    intro l hl
    refine hl.imp ?_
    intro a b hab x hx y hy
    exact lt_of_lt_of_le hℓ (by exact_mod_cast hab x hx y hy)
  rw [lu_sep hh Y.2 t _ (fun a ha => (cores_piece hc hℓ0 0 a ha).2) (conv _ (cores_sep hc hℓ0 0)),
    lu_sep hh (!Y.2) t _ (fun a ha => (bufs_piece hc hℓ0 a ha).2) (conv _ (bufs_sep hc hℓ0)),
    lu_sep hh Y.2 t _ (fun a ha => (cores_piece hc hℓ0 1 a ha).2) (conv _ (cores_sep hc hℓ0 1)),
    lu_cons, lu_nil, mul_one]
  have esign : signOf (!Y.2) * t = -(signOf Y.2 * t) := by
    cases Y.2 <;> simp [signOf]
  rw [esign]
  set s := Y.1.2.getD j 0 with hs
  set c := Y.1.1.getD j 0 with hcdef
  set rel : Site L → ℕ := fun x => (x j : ℕ) - c with hrel
  classical
  set A : Finset (Site L) := (boxOf L Y.1).filter
    (fun x => ∃ i, i % 2 = 0 ∧ inCore s ℓ i (rel x)) with hA
  set B : Finset (Site L) := (boxOf L Y.1).filter (fun x => inBuf s ℓ (rel x)) with hB
  set C : Finset (Site L) := (boxOf L Y.1).filter
    (fun x => ∃ i, i % 2 = 1 ∧ inCore s ℓ i (rel x)) with hC
  have hAB : un L (coresOf j ℓ 0 Y) = A ∪ B := by
    ext x
    rw [mem_un_cores hc hℓ0 0 (by omega), hA, hB, ← Finset.filter_or, Finset.mem_filter]
  have hBu : un L (bufsOf j ℓ Y) = B := by
    ext x
    rw [mem_un_bufs hc hℓ0, hB, Finset.mem_filter]
  have hBC : un L (coresOf j ℓ 1 Y) = B ∪ C := by
    ext x
    rw [mem_un_cores hc hℓ0 1 (by omega), hB, hC, ← Finset.filter_or, Finset.mem_filter]
    exact and_congr_right fun _ => or_comm
  rw [hAB, hBu, hBC]
  refine split hD hq hh A B C (boxOf L Y.1) ?_ ?_ ?_ ℓ hℓ ?_ (signOf Y.2 * t)
    (by rw [abs_signOf_mul]; exact ht)
  · ext x
    simp only [hA, hB, hC, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases core_or_buf s ℓ hℓ0 (rel x) with ⟨i, hi⟩ | hb
      · rcases Nat.mod_two_eq_zero_or_one i with hp | hp
        · exact Or.inl (Or.inl ⟨hx, i, hp, hi⟩)
        · exact Or.inr ⟨hx, i, hp, hi⟩
      · exact Or.inl (Or.inr ⟨hx, hb⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hA, Finset.mem_filter] at hx
    rw [hB, Finset.mem_filter] at hx'
    obtain ⟨_, i, _, hi⟩ := hx
    exact core_not_buf s ℓ i _ hi hx'.2
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hA, Finset.mem_filter] at hx
    rw [hC, Finset.mem_filter] at hx'
    obtain ⟨_, i, hip, hi⟩ := hx
    obtain ⟨_, i', hip', hi'⟩ := hx'
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · have := core_sep s ℓ i i' _ _ h1 hi hi'
      omega
    · omega
    · have := core_sep s ℓ i' i _ _ h1 hi' hi
      omega
  · intro a ha b hb
    rw [hA, Finset.mem_filter] at ha
    rw [hC, Finset.mem_filter] at hb
    obtain ⟨_, i, hip, hi⟩ := ha
    obtain ⟨_, i', hip', hi'⟩ := hb
    have hd := coord_le_l1dist a b j
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · have := core_sep s ℓ i i' _ _ h1 hi hi'
      simp only [hrel] at this
      omega
    · omega
    · have := core_sep s ℓ i' i _ _ h1 hi' hi
      simp only [hrel] at this
      omega

/-! ### Cutting a layer -/

lemma lu_flatMap_commute (hh : IsLocalHam R 1 h) (f g : SBox → List SBox) (t : ℝ)
    (Y : SBox) (l : List SBox)
    (hf : ∀ a ∈ f Y, boxOf L a.1 ⊆ boxOf L Y.1)
    (hg : ∀ Z ∈ l, ∀ b ∈ g Z, boxOf L b.1 ⊆ boxOf L Z.1)
    (hd : ∀ Z ∈ l, Disjoint (boxOf L Y.1) (boxOf L Z.1)) :
    Commute (layerUnitary L h (f Y) t) (layerUnitary L h (l.flatMap g) t) := by
  unfold layerUnitary
  apply Commute.list_prod_left
  intro u hu
  apply Commute.list_prod_right
  intro v hv
  rw [List.mem_map] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  obtain ⟨Z, hZ, hbZ⟩ := List.mem_flatMap.1 hb
  exact evol_commute _ _ (HamOn_commute hh _ _
    (Disjoint.mono (hf a ha) (hg Z hZ b hbZ) (hd Z hZ))) _ _

lemma layer_error (hD : 1 ≤ D) (hq : 1 ≤ q) (hh : IsLocalHam R 1 h)
    (hℓ : max 1 R < (ℓ : ℝ)) (t : ℝ) (ht : |t| ≤ 1) (l : List SBox)
    (hc : ∀ Y ∈ l, Cut L j ℓ Y)
    (hd : l.Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1)) :
    ‖layerUnitary L h l t - layerUnitary L h (l.flatMap (coresOf j ℓ 0)) t
        * layerUnitary L h (l.flatMap (bufsOf j ℓ)) t
        * layerUnitary L h (l.flatMap (coresOf j ℓ 1)) t‖
      ≤ Kc D R * (((l.map fun Y => (boxOf L Y.1).card).sum : ℕ) : ℝ) * Real.exp (-(ℓ : ℝ)) := by
  have hℓ0 : 0 < ℓ := by
    have : (0:ℝ) < (ℓ : ℝ) := lt_trans (lt_of_lt_of_le one_pos (le_max_left _ _)) hℓ
    exact_mod_cast this
  induction l with
  | nil => simp [lu_nil]
  | cons Y l ih =>
    rw [List.pairwise_cons] at hd
    have hcY := hc Y List.mem_cons_self
    have hcl : ∀ Z ∈ l, Cut L j ℓ Z := fun Z hZ => hc Z (List.mem_cons_of_mem _ hZ)
    have ih' := ih hcl hd.2
    simp only [List.flatMap_cons, lu_append, List.map_cons, List.sum_cons]
    have sc : ∀ (p : ℕ) (Z : SBox), Cut L j ℓ Z → ∀ a ∈ coresOf j ℓ p Z,
        boxOf L a.1 ⊆ boxOf L Z.1 := fun p Z hZ a ha => (cores_piece hZ hℓ0 p a ha).1.sub
    have sb : ∀ (Z : SBox), Cut L j ℓ Z → ∀ a ∈ bufsOf j ℓ Z, boxOf L a.1 ⊆ boxOf L Z.1 :=
      fun Z hZ a ha => (bufs_piece hZ hℓ0 a ha).1.sub
    have c1 := lu_flatMap_commute (h := h) hh (coresOf j ℓ 1) (coresOf j ℓ 0) t Y l
      (sc 1 Y hcY) (fun Z hZ => sc 0 Z (hcl Z hZ)) hd.1
    have c2 := lu_flatMap_commute (h := h) hh (coresOf j ℓ 1) (bufsOf j ℓ) t Y l
      (sc 1 Y hcY) (fun Z hZ => sb Z (hcl Z hZ)) hd.1
    have c3 := lu_flatMap_commute (h := h) hh (bufsOf j ℓ) (coresOf j ℓ 0) t Y l
      (sb Y hcY) (fun Z hZ => sc 0 Z (hcl Z hZ)) hd.1
    have e1 := cut_error hD hq hh hcY hℓ t ht
    have eY : layerUnitary L h [Y] t = evol (HamOn h (boxOf L Y.1)) (signOf Y.2 * t) := by
      rw [lu_cons, lu_nil, mul_one]
    rw [eY] at e1
    rw [lu_cons]
    have uX := lu_unitary (L := L) hh (coresOf j ℓ 0 Y) t
    have uW := lu_unitary (L := L) hh (bufsOf j ℓ Y) t
    have uZ := lu_unitary (L := L) hh (coresOf j ℓ 1 Y) t
    have uX' := lu_unitary (L := L) hh (l.flatMap (coresOf j ℓ 0)) t
    have uW' := lu_unitary (L := L) hh (l.flatMap (bufsOf j ℓ)) t
    have uZ' := lu_unitary (L := L) hh (l.flatMap (coresOf j ℓ 1)) t
    have uE := evol_unitary _ (isHerm_HamOn hh (boxOf L Y.1)) (signOf Y.2 * t)
    generalize layerUnitary L h (coresOf j ℓ 0 Y) t = x at *
    generalize layerUnitary L h (bufsOf j ℓ Y) t = w at *
    generalize layerUnitary L h (coresOf j ℓ 1 Y) t = z at *
    generalize layerUnitary L h (l.flatMap (coresOf j ℓ 0)) t = X at *
    generalize layerUnitary L h (l.flatMap (bufsOf j ℓ)) t = W at *
    generalize layerUnitary L h (l.flatMap (coresOf j ℓ 1)) t = Z at *
    generalize layerUnitary L h l t = P at *
    generalize evol (HamOn h (boxOf L Y.1)) (signOf Y.2 * t) = E at *
    have reorder : x * X * (w * W) * (z * Z) = (x * w * z) * (X * W * Z) := by
      have a1 : X * w = w * X := c3.eq.symm
      have a2 : X * z = z * X := c1.eq.symm
      have a3 : W * z = z * W := c2.eq.symm
      calc x * X * (w * W) * (z * Z) = x * (X * w) * (W * z) * Z := by simp only [mul_assoc]
        _ = x * (w * X) * (z * W) * Z := by rw [a1, a3]
        _ = x * w * (X * z) * W * Z := by simp only [mul_assoc]
        _ = x * w * (z * X) * W * Z := by rw [a2]
        _ = _ := by simp only [mul_assoc]
    rw [reorder]
    refine (norm_unitary_sub E P (x * w * z) (X * W * Z) uE
      (mul_mem (mul_mem uX' uW') uZ')).trans ?_
    refine (add_le_add e1 ih').trans (le_of_eq ?_)
    push_cast
    ring

/-- Total number of sites of a layer. -/
def lsize (L : Fin D → ℕ) (l : List SBox) : ℕ := (l.map fun Y => (boxOf L Y.1).card).sum

/-- Total number of sites of a list of layers. -/
def tsize (L : Fin D → ℕ) (lay : List (List SBox)) : ℕ := (lay.map (lsize L)).sum

lemma lsize_append (l l' : List SBox) : lsize L (l ++ l') = lsize L l + lsize L l' := by
  simp [lsize]

lemma lsize_le (l : List SBox) (S : Finset (Site L))
    (hd : l.Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1))
    (hs : ∀ a ∈ l, boxOf L a.1 ⊆ S) : lsize L l ≤ S.card := by
  induction l generalizing S with
  | nil => simp [lsize]
  | cons a l ih =>
    rw [List.pairwise_cons] at hd
    have ha := hs a List.mem_cons_self
    have h1 := ih (S \ boxOf L a.1) hd.2 (fun b hb => by
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨hs b (List.mem_cons_of_mem _ hb) hx,
        Finset.disjoint_right.1 (hd.1 b hb) hx⟩)
    have h2 := Finset.card_sdiff_add_card_eq_card ha
    unfold lsize at h1 ⊢
    rw [List.map_cons, List.sum_cons]
    omega

lemma flatMap_pairwise (f : SBox → List SBox) (l : List SBox)
    (hd : l.Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1))
    (h1 : ∀ Y ∈ l, (f Y).Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1))
    (h2 : ∀ Y ∈ l, ∀ a ∈ f Y, boxOf L a.1 ⊆ boxOf L Y.1) :
    (l.flatMap f).Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1) := by
  rw [List.pairwise_flatMap]
  refine ⟨h1, hd.imp_of_mem ?_⟩
  intro Y Z hY hZ hYZ a ha b hb
  exact Disjoint.mono (h2 Y hY a ha) (h2 Z hZ b hb) hYZ

lemma lsize_flatMap (f : SBox → List SBox) (l : List SBox)
    (h1 : ∀ Y ∈ l, (f Y).Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1))
    (h2 : ∀ Y ∈ l, ∀ a ∈ f Y, boxOf L a.1 ⊆ boxOf L Y.1) :
    lsize L (l.flatMap f) ≤ lsize L l := by
  induction l with
  | nil => simp [lsize]
  | cons Y l ih =>
    rw [List.flatMap_cons, lsize_append]
    have a := lsize_le (L := L) (f Y) (boxOf L Y.1) (h1 Y List.mem_cons_self)
      (h2 Y List.mem_cons_self)
    have b := ih (fun Z hZ => h1 Z (List.mem_cons_of_mem _ hZ))
      (fun Z hZ => h2 Z (List.mem_cons_of_mem _ hZ))
    have e : lsize L (Y :: l) = (boxOf L Y.1).card + lsize L l := by
      simp [lsize]
    omega

/-- The invariant after the first `k` directions have been cut. -/
structure Inv (L : Fin D → ℕ) (ℓ k : ℕ) (Y : SBox) : Prop where
  len1 : Y.1.1.length = D
  len2 : Y.1.2.length = D
  fit : ∀ i : Fin D, Y.1.1.getD i 0 + Y.1.2.getD i 0 ≤ L i
  done : ∀ i : Fin D, (i : ℕ) < k → ℓ ≤ Y.1.2.getD i 0 ∧ Y.1.2.getD i 0 ≤ 5 * ℓ
  todo : ∀ i : Fin D, k ≤ (i : ℕ) → Y.1.2.getD i 0 = L i

lemma Inv.cut {k : ℕ} (hk : k < D) (hL : ∀ i, ℓ ≤ L i) (hi : Inv L ℓ k Y) :
    Cut L ⟨k, hk⟩ ℓ Y :=
  ⟨hi.len1, hi.len2, hi.fit, by
    rw [hi.todo ⟨k, hk⟩ le_rfl]
    exact hL _⟩

lemma Inv.piece {k : ℕ} (hk : k < D) {Y' : SBox} (hi : Inv L ℓ k Y)
    (hp : Piece L ⟨k, hk⟩ ℓ Y Y') : Inv L ℓ (k+1) Y' := by
  refine ⟨hp.len1, hp.len2, hp.fit, fun i hik => ?_, fun i hik => ?_⟩
  · by_cases h1 : i = ⟨k, hk⟩
    · subst h1
      exact ⟨hp.low, hp.high⟩
    · have h2 : (i : ℕ) ≠ k := fun c => h1 (Fin.ext c)
      rw [hp.other i h1]
      exact hi.done i (by omega)
  · have h1 : i ≠ ⟨k, hk⟩ := by
      intro c
      subst c
      exact absurd hik (by simp)
    rw [hp.other i h1]
    exact hi.todo i (by omega)

/-- The properties of the layers after `k` cuts. -/
structure Good (L : Fin D → ℕ) (ℓ k : ℕ) (lay : List (List SBox)) : Prop where
  inv : ∀ layer ∈ lay, ∀ Y ∈ layer, Inv L ℓ k Y
  disj : ∀ layer ∈ lay, layer.Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1)

lemma refine_cons (j : ℕ) (layer : List SBox) (lay : List (List SBox)) :
    refine ℓ (layer :: lay) j =
      layer.flatMap (coresOf j ℓ 1) :: layer.flatMap (bufsOf j ℓ) ::
        layer.flatMap (coresOf j ℓ 0) :: refine ℓ lay j := by
  simp [OptLocalHamSim.Dev.Lem4.refine]

lemma lp_cons (layer : List SBox) (lay : List (List SBox)) (t : ℝ) :
    layersProduct L h (layer :: lay) t =
      layersProduct L h lay t * layerUnitary L h layer t := by
  simp [layersProduct]

lemma lp_unitary (hh : IsLocalHam R 1 h) (lay : List (List SBox)) (t : ℝ) :
    layersProduct L h lay t ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := by
  induction lay with
  | nil => simp [layersProduct]
  | cons a l ih =>
    rw [lp_cons]
    exact mul_mem ih (lu_unitary hh _ _)

lemma length_refine (j : ℕ) (lay : List (List SBox)) :
    (refine ℓ lay j).length = 3 * lay.length := by
  induction lay with
  | nil => simp [OptLocalHamSim.Dev.Lem4.refine]
  | cons a l ih =>
    rw [refine_cons]
    simp only [List.length_cons, ih]
    omega

lemma refine_step {k : ℕ} (hk : k < D) (hL : ∀ i, ℓ ≤ L i) (hℓ0 : 0 < ℓ)
    (lay : List (List SBox)) (g : Good L ℓ k lay) :
    Good L ℓ (k+1) (refine ℓ lay k) ∧ tsize L (refine ℓ lay k) ≤ 3 * tsize L lay := by
  have facts : ∀ layer ∈ lay, ∀ f : SBox → List SBox,
      (f = coresOf k ℓ 0 ∨ f = coresOf k ℓ 1 ∨ f = bufsOf k ℓ) →
      (∀ Y' ∈ layer.flatMap f, Inv L ℓ (k+1) Y') ∧
      ((layer.flatMap f).Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1)) ∧
      lsize L (layer.flatMap f) ≤ lsize L layer := by
    intro layer hl f hf
    have hp : ∀ Y ∈ layer, ∀ Y' ∈ f Y, Piece L ⟨k, hk⟩ ℓ Y Y' := by
      intro Y hY Y' hY'
      have hc := (g.inv layer hl Y hY).cut hk hL
      rcases hf with rfl | rfl | rfl
      · exact (cores_piece hc hℓ0 0 Y' hY').1
      · exact (cores_piece hc hℓ0 1 Y' hY').1
      · exact (bufs_piece hc hℓ0 Y' hY').1
    have hpw : ∀ Y ∈ layer, (f Y).Pairwise fun a b => Disjoint (boxOf L a.1) (boxOf L b.1) := by
      intro Y hY
      have hc := (g.inv layer hl Y hY).cut hk hL
      rcases hf with rfl | rfl | rfl
      · exact disj_of_sep hℓ0 _ (cores_sep hc hℓ0 0)
      · exact disj_of_sep hℓ0 _ (cores_sep hc hℓ0 1)
      · exact disj_of_sep hℓ0 _ (bufs_sep hc hℓ0)
    refine ⟨fun Y' hY' => ?_, ?_, ?_⟩
    · obtain ⟨Y, hY, h1⟩ := List.mem_flatMap.1 hY'
      exact (g.inv layer hl Y hY).piece hk (hp Y hY Y' h1)
    · exact flatMap_pairwise f layer (g.disj layer hl) hpw (fun Y hY a ha => (hp Y hY a ha).sub)
    · exact lsize_flatMap f layer hpw (fun Y hY a ha => (hp Y hY a ha).sub)
  have mem : ∀ layer' ∈ refine ℓ lay k, ∃ layer ∈ lay, ∃ f : SBox → List SBox,
      (f = coresOf k ℓ 0 ∨ f = coresOf k ℓ 1 ∨ f = bufsOf k ℓ) ∧ layer' = layer.flatMap f := by
    intro layer' h1
    obtain ⟨layer, hl, h2⟩ := List.mem_flatMap.1 h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | h2 | h2
    · exact ⟨layer, hl, _, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨layer, hl, _, Or.inr (Or.inr rfl), h2⟩
    · exact ⟨layer, hl, _, Or.inl rfl, h2⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro layer' h1 Y hY
    obtain ⟨layer, hl, f, hf, rfl⟩ := mem layer' h1
    exact (facts layer hl f hf).1 Y hY
  · intro layer' h1
    obtain ⟨layer, hl, f, hf, rfl⟩ := mem layer' h1
    exact (facts layer hl f hf).2.1
  · clear mem g
    induction lay with
    | nil => simp [OptLocalHamSim.Dev.Lem4.refine, tsize]
    | cons a l ih =>
      have ih' := ih (fun layer hl => facts layer (List.mem_cons_of_mem _ hl))
      have f0 := (facts a List.mem_cons_self _ (Or.inl rfl)).2.2
      have f1 := (facts a List.mem_cons_self _ (Or.inr (Or.inl rfl))).2.2
      have f2 := (facts a List.mem_cons_self _ (Or.inr (Or.inr rfl))).2.2
      rw [refine_cons]
      unfold tsize at ih' ⊢
      simp only [List.map_cons, List.sum_cons]
      omega

lemma refine_error (hD : 1 ≤ D) (hq : 1 ≤ q) (hh : IsLocalHam R 1 h)
    (hℓ : max 1 R < (ℓ : ℝ)) (t : ℝ) (ht : |t| ≤ 1) {k : ℕ} (hk : k < D) (hL : ∀ i, ℓ ≤ L i)
    (lay : List (List SBox)) (g : Good L ℓ k lay) :
    ‖layersProduct L h lay t - layersProduct L h (refine ℓ lay k) t‖
      ≤ Kc D R * (tsize L lay : ℝ) * Real.exp (-(ℓ : ℝ)) := by
  induction lay with
  | nil => simp [OptLocalHamSim.Dev.Lem4.refine, tsize, layersProduct]
  | cons a l ih =>
    have ih' := ih ⟨fun x hx => g.inv x (List.mem_cons_of_mem _ hx),
      fun x hx => g.disj x (List.mem_cons_of_mem _ hx)⟩
    have e := layer_error (j := ⟨k, hk⟩) hD hq hh hℓ t ht a
      (fun Y hY => (g.inv a List.mem_cons_self Y hY).cut hk hL) (g.disj a List.mem_cons_self)
    have uP := lp_unitary (L := L) hh l t
    have ux := lu_unitary (L := L) hh (a.flatMap (coresOf k ℓ 0)) t
    have uw := lu_unitary (L := L) hh (a.flatMap (bufsOf k ℓ)) t
    have uz := lu_unitary (L := L) hh (a.flatMap (coresOf k ℓ 1)) t
    rw [refine_cons, lp_cons, lp_cons, lp_cons, lp_cons]
    change ‖layerUnitary L h a t - layerUnitary L h (a.flatMap (coresOf k ℓ 0)) t
        * layerUnitary L h (a.flatMap (bufsOf k ℓ)) t
        * layerUnitary L h (a.flatMap (coresOf k ℓ 1)) t‖ ≤ _ at e
    generalize layerUnitary L h (a.flatMap (coresOf k ℓ 0)) t = x at *
    generalize layerUnitary L h (a.flatMap (bufsOf k ℓ)) t = w at *
    generalize layerUnitary L h (a.flatMap (coresOf k ℓ 1)) t = z at *
    generalize layerUnitary L h a t = u at *
    generalize layersProduct L h l t = P at *
    generalize layersProduct L h (Dev.Lem4.refine ℓ l k) t = P' at *
    have e2 : P' * x * w * z = P' * (x * w * z) := by simp only [mul_assoc]
    rw [e2]
    have key := norm_unitary_sub P u P' (x * w * z) uP (mul_mem (mul_mem ux uw) uz)
    refine key.trans ?_
    refine (add_le_add ih' e).trans (le_of_eq ?_)
    unfold tsize
    simp only [List.map_cons, List.sum_cons, lsize]
    push_cast
    ring

end Ham

end OptLocalHamSim.Dev.Lem4

namespace OptLocalHamSim

open OptLocalHamSim.Dev.Lem4

theorem chk_lemma_4 (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (R : ℝ) :
    ∃ (C μ : ℝ) (ℓ₀ LH : ℕ), 0 < C ∧ 0 < μ ∧
      ∃ layersOf : List ℕ × ℕ → List (List ((List ℕ × List ℕ) × Bool)), Computable layersOf ∧
        ∀ (L : Fin D → ℕ) (ℓbuf : ℕ), ℓ₀ ≤ ℓbuf → (∀ j, C * (ℓbuf : ℝ) ≤ (L j : ℝ)) →
          (layersOf (List.ofFn L, ℓbuf)).length ≤ LH ∧
          (∀ layer ∈ layersOf (List.ofFn L, ℓbuf), ∀ Y ∈ layer,
            BoxFits L (ℓbuf : ℝ) (C * ℓbuf) Y.1) ∧
          (∀ layer ∈ layersOf (List.ofFn L, ℓbuf),
            layer.Pairwise fun Y Y' => Disjoint (boxOf L Y.1) (boxOf L Y'.1)) ∧
          ((((layersOf (List.ofFn L, ℓbuf)).map fun layer =>
              (layer.map fun Y => (boxOf L Y.1).card).sum).sum : ℕ) : ℝ) ≤
            C * (numQubits L q : ℝ) ∧
          ∀ h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, IsLocalHam R 1 h →
            ∀ t : ℝ, |t| ≤ 1 →
              ‖evol (Ham h) t - layersProduct L h (layersOf (List.ofFn L, ℓbuf)) t‖ ≤
                C * (numQubits L q : ℝ) * Real.exp (-(μ * ℓbuf)) := by
  set C : ℝ := 5 + (3:ℝ)^D + Kc D R * (3:ℝ)^D with hCdef
  have hK := Kc_nonneg D R
  have h3 : (0:ℝ) ≤ (3:ℝ)^D := by positivity
  have hK3 : 0 ≤ Kc D R * (3:ℝ)^D := mul_nonneg hK h3
  have hC5 : 5 ≤ C := by rw [hCdef]; linarith
  have hC3 : (3:ℝ)^D ≤ C := by rw [hCdef]; linarith
  have hCK : Kc D R * (3:ℝ)^D ≤ C := by rw [hCdef]; linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, 1, ⌊max 1 R⌋₊ + 1, 3^D, hC0, one_pos, layersOf, pr_layersOf.to_comp, ?_⟩
  intro L ℓ hℓ0 hLC
  have hℓM : max 1 R < (ℓ : ℝ) := by
    refine lt_of_lt_of_le (Nat.lt_floor_add_one _) ?_
    exact_mod_cast hℓ0
  have hℓpos : 0 < ℓ := by omega
  have hL : ∀ i, ℓ ≤ L i := by
    intro i
    have h1 := hLC i
    have h2 : (ℓ : ℝ) ≤ C * (ℓ : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast h2.trans h1
  have elay : layersOf (List.ofFn L, ℓ) = layersAt (List.ofFn L) ℓ D := by
    simp [layersOf, List.length_ofFn]
  have hsucc : ∀ k, layersAt (List.ofFn L) ℓ (k+1) =
      Dev.Lem4.refine ℓ (layersAt (List.ofFn L) ℓ k) k := by
    intro k
    simp [layersAt, List.range_succ]
  have h0 : layersAt (List.ofFn L) ℓ 0 = init (List.ofFn L) := by simp [layersAt]
  set Y0 : SBox := (((List.ofFn L).map fun _ => 0, List.ofFn L), true) with hY0
  have hg1 : ∀ i : Fin D, Y0.1.1.getD i 0 = 0 := by
    intro i
    simp [hY0, List.getD_eq_getElem?_getD, i.2]
  have hg2 : ∀ i : Fin D, Y0.1.2.getD i 0 = L i := by
    intro i
    simp [hY0, List.getD_eq_getElem?_getD]
  have hbox0 : boxOf L Y0.1 = Finset.univ := by
    unfold boxOf
    apply Finset.filter_true_of_mem
    intro x _ i
    rw [hg1, hg2]
    exact ⟨Nat.zero_le _, by simp⟩
  have hinit : init (List.ofFn L) = [[Y0]] := rfl
  have hsize0 : tsize L (init (List.ofFn L)) = ∏ i, L i := by
    rw [hinit]
    simp [tsize, lsize, hbox0]
  have hgood0 : Dev.Lem4.Good L ℓ 0 (init (List.ofFn L)) := by
    rw [hinit]
    constructor
    · intro layer hl Y hY
      rw [List.mem_singleton] at hl
      subst hl
      rw [List.mem_singleton] at hY
      subst hY
      refine ⟨by simp [hY0], by simp [hY0], fun i => ?_, fun i hi => absurd hi (by omega),
        fun i _ => hg2 i⟩
      rw [hg1, hg2, Nat.zero_add]
    · intro layer hl
      rw [List.mem_singleton] at hl
      subst hl
      exact List.pairwise_singleton _ _
  have main : ∀ k ≤ D, Dev.Lem4.Good L ℓ k (layersAt (List.ofFn L) ℓ k) ∧
      tsize L (layersAt (List.ofFn L) ℓ k) ≤ 3^k * ∏ i, L i ∧
      (layersAt (List.ofFn L) ℓ k).length = 3^k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0]
      refine ⟨hgood0, by rw [hsize0, pow_zero, one_mul], by simp [init]⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, s, len⟩ := ih (by omega)
      have st := refine_step (k := k) (by omega) hL hℓpos _ g
      rw [hsucc]
      refine ⟨st.1, st.2.trans ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left 3 s
      · rw [length_refine, len, pow_succ']
  obtain ⟨g, s, len⟩ := main D le_rfl
  have hvol : ((∏ i, L i : ℕ) : ℝ) ≤ (numQubits L q : ℝ) := by
    unfold numQubits
    exact_mod_cast Nat.le_mul_of_pos_left _ hq
  rw [elay]
  refine ⟨len.le, ?_, g.disj, ?_, ?_⟩
  · intro layer hl Y hY
    have hi := g.inv layer hl Y hY
    refine ⟨hi.len1, hi.len2, fun i => ?_⟩
    have hd := hi.done i i.2
    refine ⟨by exact_mod_cast hd.1, ?_, hi.fit i⟩
    have h1 : (Y.1.2.getD i 0 : ℝ) ≤ 5 * (ℓ : ℝ) := by exact_mod_cast hd.2
    exact h1.trans (mul_le_mul_of_nonneg_right hC5 (Nat.cast_nonneg _))
  · have h1 : (tsize L (layersAt (List.ofFn L) ℓ D) : ℝ)
        ≤ (3:ℝ)^D * ((∏ i, L i : ℕ) : ℝ) := by exact_mod_cast s
    exact h1.trans (mul_le_mul hC3 hvol (Nat.cast_nonneg _) hC0.le)
  · intro h hh t ht
    have err : ∀ k ≤ D, ‖evol (Ham h) t - layersProduct L h (layersAt (List.ofFn L) ℓ k) t‖
        ≤ Kc D R * (((3:ℝ)^k - 1) * ((∏ i, L i : ℕ) : ℝ)) * Real.exp (-(ℓ : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have e : layersProduct L h (layersAt (List.ofFn L) ℓ 0) t = evol (Ham h) t := by
          rw [h0, hinit, lp_cons, lu_cons, lu_nil, mul_one, hbox0]
          have e1 : layersProduct L h [] t = 1 := by simp [layersProduct]
          have e2 : HamOn h Finset.univ = Ham h := by
            unfold HamOn Ham
            rw [Finset.filter_true_of_mem (fun Z _ => Finset.subset_univ Z)]
          have e3 : signOf Y0.2 * t = t := by simp [hY0, signOf]
          rw [e1, one_mul, e2, e3]
        rw [e, sub_self, norm_zero, pow_zero, sub_self, zero_mul, mul_zero, zero_mul]
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        obtain ⟨gk, sk, _⟩ := main k (by omega)
        have st := refine_error (h := h) hD hq hh hℓM t ht (k := k) (by omega) hL _ gk
        rw [← hsucc] at st
        refine (norm_sub_le_norm_sub_add_norm_sub _
          (layersProduct L h (layersAt (List.ofFn L) ℓ k) t) _).trans ?_
        refine (add_le_add ih' st).trans ?_
        rw [← add_mul, ← mul_add]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ hK
        have h1 : (tsize L (layersAt (List.ofFn L) ℓ k) : ℝ)
            ≤ (3:ℝ)^k * ((∏ i, L i : ℕ) : ℝ) := by exact_mod_cast sk
        have h2 : (0:ℝ) ≤ (3:ℝ)^k * ((∏ i, L i : ℕ) : ℝ) := by positivity
        rw [pow_succ]
        have h4 : (0:ℝ) ≤ ((∏ i, L i : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    refine (err D le_rfl).trans ?_
    rw [one_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h4 : (0:ℝ) ≤ ((∏ i, L i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : Kc D R * (((3:ℝ)^D - 1) * ((∏ i, L i : ℕ) : ℝ))
        ≤ (Kc D R * (3:ℝ)^D) * ((∏ i, L i : ℕ) : ℝ) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_mul_of_nonneg_right (by linarith) h4
    exact h1.trans (mul_le_mul hCK hvol h4 hC0.le)

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_4 := @OptLocalHamSim.chk_lemma_4
