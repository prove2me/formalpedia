-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:21:17.585166+00:00
-- url     : https://prove2.me/submissions/52cde9be-ffb6-48da-98ec-a2aefecebb66

import Definitions.hex_06.hex_39.Def_LindbladQueryOptimal_Simulation_Reuse

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open LindbladQueryOptimal.Simulation
attribute [local instance] Classical.propDecidable Classical.decEq

namespace L8

variable {p c : ℕ}

/-! ### Part A: the action of the reuse stages -/

def jmap {N : ℕ} (l : Fin N) : Sum (Fin p) (Fin c) → ReuseSpace N p c
  | .inl a => .inl (l, a)
  | .inr z => .inr z

lemma jmap_injective {N : ℕ} (l : Fin N) : Function.Injective (jmap (p := p) (c := c) l) := by
  intro x y h
  rcases x with a | a <;> rcases y with b | b <;> simp_all [jmap]

lemma reuseEmbedding_eq {N : ℕ} (l : Fin N) :
    reuseEmbedding (s := N) (p := p) (c := c) l =
      Matrix.of (fun x z => if x = jmap l z then 1 else 0) := by
  ext x z
  rcases x with ⟨l', a⟩ | x <;> rcases z with b | z <;> simp [reuseEmbedding, jmap]

lemma embH_mul {N : ℕ} (l : Fin N) (Ψ : Matrix (ReuseSpace N p c) (Fin p) ℂ) :
    (reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * Ψ = fun z b => Ψ (jmap l z) b := by
  ext z b
  rw [Matrix.mul_apply, reuseEmbedding_eq]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  simp [apply_ite (star : ℂ → ℂ), Finset.sum_ite_eq']

lemma emb_mul_apply {N : ℕ} (l : Fin N) (Y : Matrix (Sum (Fin p) (Fin c)) (Fin p) ℂ)
    (x : ReuseSpace N p c) (b : Fin p) :
    (reuseEmbedding (s := N) (p := p) (c := c) l * Y) x b =
      ∑ z, if x = jmap l z then Y z b else 0 := by
  rw [Matrix.mul_apply, reuseEmbedding_eq]
  simp [Matrix.of_apply]

lemma stage_mul (S : Op (Sum (Fin p) (Fin c))) {N : ℕ} (l : Fin N)
    (Ψ : Matrix (ReuseSpace N p c) (Fin p) ℂ) :
    reuseStage S l * Ψ = Ψ + reuseEmbedding (s := N) (p := p) (c := c) l *
      (S * ((reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * Ψ) -
        (reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * Ψ) := by
  unfold reuseStage
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

lemma stage_apply_on (S : Op (Sum (Fin p) (Fin c))) {N : ℕ} (l : Fin N)
    (Ψ : Matrix (ReuseSpace N p c) (Fin p) ℂ) (z : Sum (Fin p) (Fin c)) (b : Fin p) :
    (reuseStage S l * Ψ) (jmap l z) b =
      (S * ((reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * Ψ)) z b := by
  rw [stage_mul, Matrix.add_apply, emb_mul_apply]
  rw [Finset.sum_eq_single z]
  · rw [if_pos rfl, Matrix.sub_apply, embH_mul]; ring
  · intro z' _ hz'
    rw [if_neg]; intro h; exact hz' (jmap_injective l h).symm
  · intro h; exact absurd (Finset.mem_univ z) h

lemma stage_apply_off (S : Op (Sum (Fin p) (Fin c))) {N : ℕ} (l : Fin N)
    (Ψ : Matrix (ReuseSpace N p c) (Fin p) ℂ) (x : ReuseSpace N p c)
    (hx : ∀ z, x ≠ jmap l z) (b : Fin p) :
    (reuseStage S l * Ψ) x b = Ψ x b := by
  rw [stage_mul, Matrix.add_apply, emb_mul_apply]
  rw [Finset.sum_eq_zero (fun z _ => if_neg (hx z)), add_zero]

/-- stage operator indexed by naturals -/
def stageN (S : Op (Sum (Fin p) (Fin c))) (N : ℕ) (l : ℕ) : Op (ReuseSpace N p c) :=
  if h : l < N then reuseStage S ⟨l, h⟩ else 1

def prodUpTo (S : Op (Sum (Fin p) (Fin c))) (N : ℕ) : ℕ → Op (ReuseSpace N p c)
  | 0 => 1
  | m+1 => stageN S N m * prodUpTo S N m

lemma fold_eq_prodUpTo (S : Op (Sum (Fin p) (Fin c))) (N : ℕ) :
    (List.ofFn (reuseStage (s := N) S)).foldl (fun A U => U * A) 1 = prodUpTo S N N := by
  have key : ∀ m (h : m ≤ N), (List.ofFn (fun i : Fin m => reuseStage (s := N) S
      (Fin.castLE h i))).foldl (fun A U => U * A) 1 = prodUpTo S N m := by
    intro m
    induction m with
    | zero => intro h; simp [prodUpTo]
    | succ m ih =>
      intro h
      have hf : (fun i : Fin m => reuseStage (s := N) S (Fin.castLE h i.castSucc)) =
          (fun i => reuseStage S (Fin.castLE (Nat.le_of_succ_le h) i)) := by
        funext i; congr 1
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, hf, ih (Nat.le_of_succ_le h)]
      simp only [List.foldl_cons, List.foldl_nil, prodUpTo, stageN, dif_pos (Nat.lt_of_succ_le h)]
      rfl
  have := key N le_rfl
  simpa using this

def uvec (N k : ℕ) : Matrix (ReuseSpace N p c) (Fin p) ℂ := fun x b => match x with
  | .inl (l, a) => if l.val < k ∧ a = b then 1 else 0
  | .inr _ => 0

def G (S : Op (Sum (Fin p) (Fin c))) (t : ℕ) : Matrix (Fin c) (Fin p) ℂ :=
  ∑ t' ∈ Finset.range t, S.toBlocks₂₂ ^ t' * S.toBlocks₂₁

def Out (S : Op (Sum (Fin p) (Fin c))) (t : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  S.toBlocks₁₁ + S.toBlocks₁₂ * G S t

lemma G_zero (S : Op (Sum (Fin p) (Fin c))) : G S 0 = 0 := by simp [G]

lemma G_succ (S : Op (Sum (Fin p) (Fin c))) (t : ℕ) :
    G S (t+1) = S.toBlocks₂₁ + S.toBlocks₂₂ * G S t := by
  unfold G
  rw [Finset.sum_range_succ', Matrix.mul_sum, pow_zero, Matrix.one_mul, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t' _
  rw [pow_succ', Matrix.mul_assoc]

def Psi (S : Op (Sum (Fin p) (Fin c))) (N m k : ℕ) : Matrix (ReuseSpace N p c) (Fin p) ℂ :=
  fun x b => match x with
  | .inl (l, a) => if l.val < m then Out S l.val a b else (if l.val < k ∧ a = b then 1 else 0)
  | .inr z => G S m z b

lemma S_mul_fromRows (S : Op (Sum (Fin p) (Fin c))) (t : ℕ) :
    S * Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℂ) (G S t) =
      Matrix.fromRows (Out S t) (G S (t+1)) := by
  have h : S * Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℂ) (G S t) =
      Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℂ) (G S t) := by
    rw [Matrix.fromBlocks_toBlocks]
  rw [h, Matrix.fromBlocks_mul_fromRows, G_succ, Out]
  simp

lemma prod_mul_uvec (S : Op (Sum (Fin p) (Fin c))) (N k : ℕ) (hk : k ≤ N) :
    ∀ m, m ≤ k → prodUpTo S N m * uvec (p := p) (c := c) N k = Psi S N m k := by
  intro m
  induction m with
  | zero =>
    intro _
    ext x b
    rcases x with ⟨l, a⟩ | z
    · simp [prodUpTo, uvec, Psi, Matrix.one_mul]
    · simp [prodUpTo, uvec, Psi, G_zero, Matrix.one_mul]
  | succ m ih =>
    intro hm
    have hmN : m < N := by omega
    have hmk : m < k := by omega
    rw [prodUpTo, Matrix.mul_assoc, ih (by omega), stageN, dif_pos hmN]
    have hY : (reuseEmbedding (s := N) (p := p) (c := c) ⟨m, hmN⟩)ᴴ * Psi S N m k =
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℂ) (G S m) := by
      rw [embH_mul]
      ext (a|z) b
      · simp [jmap, Psi, Matrix.one_apply, hmk]
      · simp [jmap, Psi]
    ext x b
    rcases x with ⟨l, a⟩ | z
    · by_cases hl : l.val = m
      · have hx : (Sum.inl (l, a) : ReuseSpace N p c) = jmap ⟨m, hmN⟩ (.inl a) := by
          simp [jmap]; exact Fin.ext hl
        rw [hx, stage_apply_on, hY, S_mul_fromRows]
        simp [jmap, Psi]
      · rw [stage_apply_off]
        · simp only [Psi]
          by_cases hlm : l.val < m
          · rw [if_pos hlm, if_pos (by omega)]
          · have h1 : ¬ (l.val < m + 1) := by omega
            rw [if_neg hlm, if_neg h1]
        · intro z h
          rcases z with a' | z' <;> simp [jmap] at h
          exact hl (by rw [h.1])
    · have hx : (Sum.inr z : ReuseSpace N p c) = jmap ⟨m, hmN⟩ (.inr z) := rfl
      rw [hx, stage_apply_on, hY, S_mul_fromRows]
      simp [jmap, Psi]


def Phi (S : Op (Sum (Fin p) (Fin c))) (k : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  ∑ t ∈ Finset.range k, Out S t

lemma sum_range_filter (N k : ℕ) (hk : k ≤ N) (g : ℕ → ℂ) :
    ∑ t ∈ Finset.range N, (if t < k then g t else 0) = ∑ t ∈ Finset.range k, g t := by
  rw [← Finset.sum_filter]
  congr 1
  ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma uvecH_Psi (S : Op (Sum (Fin p) (Fin c))) (N k : ℕ) (hk : k ≤ N) :
    (uvec (p := p) (c := c) N k)ᴴ * Psi S N k k = Phi S k := by
  ext a' b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, uvec, Psi]
  simp only [apply_ite (star : ℂ → ℂ), star_one, star_zero, zero_mul, Finset.sum_const_zero,
    add_zero, ite_mul, one_mul]
  rw [Phi, Matrix.sum_apply]
  have h1 : ∀ l : Fin N, (∑ a : Fin p, if l.val < k ∧ a = a' then
      (if l.val < k then Out S l.val a b else (if l.val < k ∧ a = b then 1 else 0)) else 0) =
      if l.val < k then Out S l.val a' b else 0 := by
    intro l
    by_cases hl : l.val < k
    · simp [hl]
    · simp [hl]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < k then Out S t a' b else 0) N]
  exact sum_range_filter N k hk _

lemma reuseStage_conjTranspose (S : Op (Sum (Fin p) (Fin c))) {N : ℕ} (l : Fin N) :
    (reuseStage S l)ᴴ = reuseStage Sᴴ l := by
  unfold reuseStage
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma uvecH_stage (S : Op (Sum (Fin p) (Fin c))) (N k : ℕ) (l : Fin N) (hl : k ≤ l.val) :
    (uvec (p := p) (c := c) N k)ᴴ * reuseStage S l = (uvec (p := p) (c := c) N k)ᴴ := by
  have h0 : (reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * uvec (p := p) (c := c) N k = 0 := by
    rw [embH_mul]
    ext (a|z) b
    · simp [jmap, uvec]; intro h; omega
    · simp [jmap, uvec]
  have h : (reuseStage S l)ᴴ * uvec (p := p) (c := c) N k = uvec (p := p) (c := c) N k := by
    rw [reuseStage_conjTranspose, stage_mul, h0, Matrix.mul_zero, sub_zero, Matrix.mul_zero,
      add_zero]
  calc (uvec (p := p) (c := c) N k)ᴴ * reuseStage S l
      = ((reuseStage S l)ᴴ * uvec (p := p) (c := c) N k)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (uvec (p := p) (c := c) N k)ᴴ := by rw [h]

lemma uvecH_prod (S : Op (Sum (Fin p) (Fin c))) (N k : ℕ) (hk : k ≤ N) :
    ∀ d, k + d ≤ N → (uvec (p := p) (c := c) N k)ᴴ * prodUpTo S N (k + d) * uvec (p := p) (c := c) N k =
      Phi S k := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [add_zero, Matrix.mul_assoc, prod_mul_uvec S N k hk k le_rfl, uvecH_Psi S N k hk]
  | succ d ih =>
    intro h
    rw [show k + (d + 1) = (k + d) + 1 by omega, prodUpTo, stageN, dif_pos (by omega),
      ← Matrix.mul_assoc, uvecH_stage S N k _ (by simp)]
    exact ih (by omega)

theorem closed_form (S : Op (Sum (Fin p) (Fin c))) (N k : ℕ) (hk : k ≤ N) :
    (uvec (p := p) (c := c) N k)ᴴ *
      (List.ofFn (reuseStage (s := N) S)).foldl (fun A U => U * A) 1 * uvec (p := p) (c := c) N k = Phi S k := by
  rw [fold_eq_prodUpTo]
  have := uvecH_prod S N k hk (N - k) (by omega)
  rwa [show k + (N - k) = N by omega] at this


/-! ### Part B: the reuse blocks in closed form -/

lemma sum_fin_val_zero {k : ℕ} (hk : 0 < k) (f : Fin k → ℂ) :
    ∑ l : Fin k, (if l.val = 0 then f l else 0) = f ⟨0, hk⟩ := by
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro l _ hl
    rw [if_neg]; intro h; exact hl (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fourier_mul_public (k : ℕ) (hk : 0 < k) :
    reuseFourier k p c * reusePublic k p c =
      ((Real.sqrt k : ℂ)⁻¹) • uvec (p := p) (c := c) k k := by
  ext x b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases x with ⟨l, a⟩ | z
  · simp only [reuseFourier, reusePublic, uvec, Matrix.smul_apply, smul_eq_mul]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    have h1 : ∀ l' : Fin k, (∑ a' : Fin p, if l'.val = 0 ∧ a' = b then
        (if a = a' then (Real.sqrt (k : ℝ) : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
          (l.val : ℂ) * (l'.val : ℂ) / (k : ℂ)) else 0) else 0) =
        if l'.val = 0 then (if a = b then (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (l.val : ℂ) * (l'.val : ℂ) / (k : ℂ)) else 0)
        else 0 := by
      intro l'
      by_cases hl : l'.val = 0
      · simp [hl]
      · simp [hl]
    rw [Finset.sum_congr rfl (fun l' _ => h1 l'), sum_fin_val_zero hk]
    simp [l.isLt]
  · simp [reuseFourier, reusePublic, uvec]

lemma reuseBlock_eq (S : Op (Sum (Fin p) (Fin c))) (k : ℕ) (hk : 0 < k) :
    reuseBlock k S = ((k : ℂ)⁻¹) • Phi S k := by
  have hF := fourier_mul_public (p := p) (c := c) k hk
  have hFH : (reusePublic k p c)ᴴ * (reuseFourier k p c)ᴴ =
      ((Real.sqrt k : ℂ)⁻¹) • (uvec (p := p) (c := c) k k)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_smul]
    congr 1
    simp [Complex.conj_ofReal]
  have hsq : ((Real.sqrt k : ℂ)⁻¹) * ((Real.sqrt k : ℂ)⁻¹) = (k : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]
    simp
  unfold reuseBlock reuseUnitary
  calc (reusePublic k p c)ᴴ * ((reuseFourier k p c)ᴴ *
        (List.ofFn (reuseStage (s := k) S)).foldl (fun A U => U * A) 1 *
        reuseFourier k p c) * reusePublic k p c
      = ((reusePublic k p c)ᴴ * (reuseFourier k p c)ᴴ) *
          (List.ofFn (reuseStage (s := k) S)).foldl (fun A U => U * A) 1 *
          (reuseFourier k p c * reusePublic k p c) := by
        simp only [Matrix.mul_assoc]
    _ = (((Real.sqrt k : ℂ)⁻¹) • (uvec (p := p) (c := c) k k)ᴴ) *
          (List.ofFn (reuseStage (s := k) S)).foldl (fun A U => U * A) 1 *
          (((Real.sqrt k : ℂ)⁻¹) • uvec (p := p) (c := c) k k) := by rw [hFH, hF]
    _ = (((Real.sqrt k : ℂ)⁻¹) * ((Real.sqrt k : ℂ)⁻¹)) •
          ((uvec (p := p) (c := c) k k)ᴴ *
          (List.ofFn (reuseStage (s := k) S)).foldl (fun A U => U * A) 1 *
          uvec (p := p) (c := c) k k) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((k : ℂ)⁻¹) • Phi S k := by rw [hsq, closed_form S k k le_rfl]

/-! ### Part C: the error identity -/

section errid
variable {i : ℕ}

lemma G_mul_Vin (S : Op (Sum (Fin p) (Fin c))) (Vin : Matrix (Fin p) (Fin i) ℂ)
    (Γ : Matrix (Fin c) (Fin i) ℂ) (h2 : S.toBlocks₂₁ * Vin + S.toBlocks₂₂ * Γ = Γ) (t : ℕ) :
    G S t * Vin = Γ - S.toBlocks₂₂ ^ t * Γ := by
  induction t with
  | zero => rw [G_zero, Matrix.zero_mul, pow_zero, Matrix.one_mul, sub_self]
  | succ t ih =>
    rw [G_succ, Matrix.add_mul, Matrix.mul_assoc, ih, Matrix.mul_sub, pow_succ', Matrix.mul_assoc]
    have h3 : S.toBlocks₂₁ * Vin = Γ - S.toBlocks₂₂ * Γ := by
      rw [eq_sub_iff_add_eq]; exact h2
    rw [h3]; abel

lemma Out_mul_Vin (S : Op (Sum (Fin p) (Fin c))) (Vin V : Matrix (Fin p) (Fin i) ℂ)
    (Γ : Matrix (Fin c) (Fin i) ℂ) (h1 : S.toBlocks₁₁ * Vin + S.toBlocks₁₂ * Γ = V)
    (h2 : S.toBlocks₂₁ * Vin + S.toBlocks₂₂ * Γ = Γ) (t : ℕ) :
    Out S t * Vin = V - S.toBlocks₁₂ * (S.toBlocks₂₂ ^ t * Γ) := by
  rw [Out, Matrix.add_mul, Matrix.mul_assoc, G_mul_Vin S Vin Γ h2 t, Matrix.mul_sub, ← h1]
  abel

lemma Phi_mul_Vin (S : Op (Sum (Fin p) (Fin c))) (Vin V : Matrix (Fin p) (Fin i) ℂ)
    (Γ : Matrix (Fin c) (Fin i) ℂ) (h1 : S.toBlocks₁₁ * Vin + S.toBlocks₁₂ * Γ = V)
    (h2 : S.toBlocks₂₁ * Vin + S.toBlocks₂₂ * Γ = Γ) (k : ℕ) :
    Phi S k * Vin = (k : ℂ) • V -
      S.toBlocks₁₂ * (∑ t ∈ Finset.range k, S.toBlocks₂₂ ^ t) * Γ := by
  rw [Phi, Matrix.sum_mul]
  simp only [Out_mul_Vin S Vin V Γ h1 h2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_assoc]

lemma reuseBlock_mul_Vin (S : Op (Sum (Fin p) (Fin c))) (Vin V : Matrix (Fin p) (Fin i) ℂ)
    (Γ : Matrix (Fin c) (Fin i) ℂ) (h1 : S.toBlocks₁₁ * Vin + S.toBlocks₁₂ * Γ = V)
    (h2 : S.toBlocks₂₁ * Vin + S.toBlocks₂₂ * Γ = Γ) (k : ℕ) (hk : 0 < k) :
    reuseBlock k S * Vin = V - S.toBlocks₁₂ * movingAverage k S.toBlocks₂₂ * Γ := by
  rw [reuseBlock_eq S k hk, Matrix.smul_mul, Phi_mul_Vin S Vin V Γ h1 h2, smul_sub, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul, movingAverage, Matrix.mul_smul,
    Matrix.smul_mul]

lemma lcu_error (S : Op (Sum (Fin p) (Fin c))) {s : ℕ} (lam : Fin s → ℂ) (hlam : ∑ j, lam j = 1)
    (Vin V : Matrix (Fin p) (Fin i) ℂ)
    (Γ : Matrix (Fin c) (Fin i) ℂ) (h1 : S.toBlocks₁₁ * Vin + S.toBlocks₁₂ * Γ = V)
    (h2 : S.toBlocks₂₁ * Vin + S.toBlocks₂₂ * Γ = Γ) :
    V - lcuReuse lam S * Vin = S.toBlocks₁₂ * reuseErrorPolynomial lam S.toBlocks₂₂ * Γ := by
  rw [lcuReuse, Matrix.sum_mul]
  simp only [Matrix.smul_mul]
  simp only [reuseBlock_mul_Vin S Vin V Γ h1 h2 _ (Nat.succ_pos _)]
  rw [reuseErrorPolynomial, Matrix.mul_sum, Matrix.sum_mul]
  simp only [smul_sub, Finset.sum_sub_distrib, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.sum_smul, hlam, one_smul]
  abel

end errid


/-! ### Part D: the SELECT program -/

lemma embH_mul' {N : ℕ} {κ : Type} (l : Fin N) (Ψ : Matrix (ReuseSpace N p c) κ ℂ) :
    (reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * Ψ = fun z b => Ψ (jmap l z) b := by
  ext z b
  rw [Matrix.mul_apply, reuseEmbedding_eq]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  simp [apply_ite (star : ℂ → ℂ), Finset.sum_ite_eq']

lemma emb_isometry {N : ℕ} (l : Fin N) :
    (reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ * reuseEmbedding (s := N) (p := p) (c := c) l
      = 1 := by
  rw [embH_mul']
  ext z z'
  rw [reuseEmbedding_eq]
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : z = z'
  · simp [h]
  · rw [if_neg (fun h' => h (jmap_injective l h')), if_neg h]

def Emb (p c : ℕ) {s : ℕ} (l j : Fin s) :
    Matrix (ReuseSpace s p c × Fin s) (Sum (Fin p) (Fin c)) ℂ :=
  fun x z => if x.2 = j then reuseEmbedding (s := s) (p := p) (c := c) l x.1 z else 0

lemma Emb_orth {s : ℕ} (l i j : Fin s) :
    (Emb p c l i)ᴴ * Emb p c l j = if i = j then 1 else 0 := by
  ext z z'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Emb]
  have hI := congrFun (congrFun (emb_isometry (p := p) (c := c) l) z) z'
  rw [Matrix.mul_apply] at hI
  simp only [Matrix.conjTranspose_apply] at hI
  by_cases hij : i = j
  · subst hij
    simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hI]
  · rw [if_neg hij, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro j' _
    by_cases h1 : j' = i
    · subst h1; rw [if_neg hij, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

lemma sum_Emb {s : ℕ} (l : Fin s) (X : Op (Sum (Fin p) (Fin c))) :
    ∑ j, Emb p c l j * X * (Emb p c l j)ᴴ =
      Matrix.blockDiagonal (fun _ : Fin s => reuseEmbedding (s := s) (p := p) (c := c) l * X *
        (reuseEmbedding (s := s) (p := p) (c := c) l)ᴴ) := by
  ext ⟨x, j1⟩ ⟨y, j2⟩
  rw [Matrix.sum_apply, Matrix.blockDiagonal_apply]
  have h : ∀ j, (Emb p c l j * X * (Emb p c l j)ᴴ) (x, j1) (y, j2) =
      if j1 = j ∧ j2 = j then (reuseEmbedding (s := s) (p := p) (c := c) l * X *
        (reuseEmbedding (s := s) (p := p) (c := c) l)ᴴ) x y else 0 := by
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emb]
    by_cases h1 : j1 = j <;> by_cases h2 : j2 = j <;> simp [h1, h2]
  simp only [h]
  by_cases h12 : j1 = j2
  · subst h12; simp
  · rw [if_neg h12]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]; rintro ⟨a1, a2⟩; exact h12 (a1.trans a2.symm)

def eqv (s p c : ℕ) : Fin (Fintype.card (ReuseSpace s p c × Fin s)) ≃ ReuseSpace s p c × Fin s :=
  (Fintype.equivFin _).symm

def layer (s p c : ℕ) (l : Fin s) :
    QueryLayer (Fintype.card (ReuseSpace s p c × Fin s)) (p + c) where
  copies := s
  embed j := (Emb p c l j).submatrix (eqv s p c) (sumCoordinates p c)
  orthogonal i j := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Emb_orth]
    split_ifs
    · exact Matrix.submatrix_one_equiv _
    · ext x y; simp

lemma submatrix_sum {α β : Type} {s : ℕ} (e : α ≃ β) (M : Fin s → Matrix β β ℂ) :
    ∑ j, (M j).submatrix e e = (∑ j, M j).submatrix e e := by
  ext x y; simp [Matrix.sum_apply]

/-- transport of a block-diagonal copy -/
def Tr (s p c : ℕ) (M : Op (ReuseSpace s p c)) :
    Op (Fin (Fintype.card (ReuseSpace s p c × Fin s))) :=
  (Matrix.blockDiagonal (fun _ : Fin s => M)).submatrix (eqv s p c) (eqv s p c)

lemma Tr_mul {s : ℕ} (A B : Op (ReuseSpace s p c)) : Tr s p c (A * B) = Tr s p c A * Tr s p c B := by
  unfold Tr
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]

lemma Tr_one {s : ℕ} : Tr s p c (1 : Op (ReuseSpace s p c)) = 1 := by
  unfold Tr
  rw [show (fun _ : Fin s => (1 : Op (ReuseSpace s p c))) = 1 from rfl, Matrix.blockDiagonal_one]
  exact Matrix.submatrix_one_equiv _

lemma Tr_conjTranspose {s : ℕ} (A : Op (ReuseSpace s p c)) : (Tr s p c A)ᴴ = Tr s p c Aᴴ := by
  unfold Tr
  rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

lemma layer_matrix (S : Op (Sum (Fin p) (Fin c))) {s : ℕ} (l : Fin s) :
    queryLayerMatrix (layer s p c l) (numberedTransducer S) = Tr s p c (reuseStage S l) := by
  have hN : numberedTransducer S =
      S.submatrix (sumCoordinates p c) (sumCoordinates p c) := rfl
  unfold queryLayerMatrix
  simp only [layer]
  rw [hN]
  have h1 : ∀ j, (Emb p c l j).submatrix (eqv s p c) (sumCoordinates p c) *
      ((Emb p c l j).submatrix (eqv s p c) (sumCoordinates p c))ᴴ =
      (Emb p c l j * (1 : Op (Sum (Fin p) (Fin c))) * (Emb p c l j)ᴴ).submatrix (eqv s p c)
        (eqv s p c) := by
    intro j
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.mul_one]
  have h2 : ∀ j, (Emb p c l j).submatrix (eqv s p c) (sumCoordinates p c) *
      S.submatrix (sumCoordinates p c) (sumCoordinates p c) *
      ((Emb p c l j).submatrix (eqv s p c) (sumCoordinates p c))ᴴ =
      (Emb p c l j * S * (Emb p c l j)ᴴ).submatrix (eqv s p c) (eqv s p c) := by
    intro j
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [h1, h2]
  change 1 - ∑ x : Fin s, (Emb p c l x * (1 : Op (Sum (Fin p) (Fin c))) *
      (Emb p c l x)ᴴ).submatrix (eqv s p c) (eqv s p c) +
    ∑ x : Fin s, (Emb p c l x * S * (Emb p c l x)ᴴ).submatrix (eqv s p c) (eqv s p c) =
    Tr s p c (reuseStage S l)
  rw [submatrix_sum, submatrix_sum, sum_Emb, sum_Emb]
  unfold Tr
  have key : (1 : Op (ReuseSpace s p c × Fin s)) -
      Matrix.blockDiagonal (fun _ : Fin s => reuseEmbedding (s := s) (p := p) (c := c) l *
        (1 : Op (Sum (Fin p) (Fin c))) * (reuseEmbedding (s := s) (p := p) (c := c) l)ᴴ) +
      Matrix.blockDiagonal (fun _ : Fin s => reuseEmbedding (s := s) (p := p) (c := c) l * S *
        (reuseEmbedding (s := s) (p := p) (c := c) l)ᴴ) =
      Matrix.blockDiagonal (fun _ : Fin s => reuseStage S l) := by
    ext ⟨x, j1⟩ ⟨y, j2⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.blockDiagonal_apply, Matrix.one_apply,
      reuseStage, Matrix.mul_one]
    by_cases h : j1 = j2
    · subst h
      simp only [if_true, Prod.mk.injEq, and_true]
      abel
    · simp [h]
  rw [← key]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.one_apply]

def gates (s p c : ℕ) : List (ReuseGate (Fintype.card (ReuseSpace s p c × Fin s)) (p + c)) :=
  List.ofFn (fun l : Fin s => ReuseGate.select (layer s p c l))

lemma count_gates (s : ℕ) : reuseQueryCount (gates s p c) = s := by
  unfold reuseQueryCount gates
  simp [List.map_ofFn, List.sum_ofFn]

lemma foldl_Tr {s : ℕ} (f : Fin s → Op (ReuseSpace s p c)) :
    ∀ (L : List (Fin s)) (X : Op (ReuseSpace s p c)),
      L.foldl (fun A l => Tr s p c (f l) * A) (Tr s p c X) =
        Tr s p c (L.foldl (fun A l => f l * A) X) := by
  intro L
  induction L with
  | nil => intro X; rfl
  | cons l L ih => intro X; simp only [List.foldl_cons]; rw [← Tr_mul, ih]

lemma program_matrix (S : Op (Sum (Fin p) (Fin c))) (s : ℕ) :
    reuseProgramMatrix (gates s p c) (numberedTransducer S) =
      Tr s p c ((List.ofFn (reuseStage (s := s) S)).foldl (fun A U => U * A) 1) := by
  unfold reuseProgramMatrix gates
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.foldl_map, List.foldl_map]
  simp only [layer_matrix]
  rw [← Tr_one, foldl_Tr]


/-! ### Part E: unitarity -/

lemma stage_unitary (S : Op (Sum (Fin p) (Fin c))) (hS1 : Sᴴ * S = 1) (hS2 : S * Sᴴ = 1)
    {N : ℕ} (l : Fin N) :
    (reuseStage S l)ᴴ * reuseStage S l = 1 ∧ reuseStage S l * (reuseStage S l)ᴴ = 1 := by
  rw [reuseStage_conjTranspose]
  have hJ := emb_isometry (p := p) (c := c) l
  have hJ' : ∀ X : Matrix (Sum (Fin p) (Fin c)) (ReuseSpace N p c) ℂ,
      (reuseEmbedding (s := N) (p := p) (c := c) l)ᴴ *
        (reuseEmbedding (s := N) (p := p) (c := c) l * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hS1' : ∀ X : Matrix (Sum (Fin p) (Fin c)) (ReuseSpace N p c) ℂ, Sᴴ * (S * X) = X :=
    fun X => by rw [← Matrix.mul_assoc, hS1, Matrix.one_mul]
  have hS2' : ∀ X : Matrix (Sum (Fin p) (Fin c)) (ReuseSpace N p c) ℂ, S * (Sᴴ * X) = X :=
    fun X => by rw [← Matrix.mul_assoc, hS2, Matrix.one_mul]
  unfold reuseStage
  constructor
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, hJ', hS1']
    abel
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, hJ', hS2']
    abel

lemma foldl_unitary {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (L : List (Op α)) (X : Op α), (∀ U ∈ L, Uᴴ * U = 1 ∧ U * Uᴴ = 1) →
      Xᴴ * X = 1 ∧ X * Xᴴ = 1 →
      (L.foldl (fun A U => U * A) X)ᴴ * L.foldl (fun A U => U * A) X = 1 ∧
      L.foldl (fun A U => U * A) X * (L.foldl (fun A U => U * A) X)ᴴ = 1 := by
  intro L
  induction L with
  | nil => intro X _ hX; exact hX
  | cons U L ih =>
    intro X hL hX
    simp only [List.foldl_cons]
    apply ih
    · intro V hV; exact hL V (List.mem_cons_of_mem _ hV)
    · obtain ⟨h1, h2⟩ := hL U List.mem_cons_self
      constructor
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h1,
          Matrix.one_mul, hX.1]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X, hX.2,
          Matrix.one_mul, h2]

lemma program_unitary (S : Op (Sum (Fin p) (Fin c))) (hS1 : Sᴴ * S = 1) (hS2 : S * Sᴴ = 1)
    (s : ℕ) :
    (reuseProgramMatrix (gates s p c) (numberedTransducer S))ᴴ *
        reuseProgramMatrix (gates s p c) (numberedTransducer S) = 1 ∧
      reuseProgramMatrix (gates s p c) (numberedTransducer S) *
        (reuseProgramMatrix (gates s p c) (numberedTransducer S))ᴴ = 1 := by
  rw [program_matrix, Tr_conjTranspose, ← Tr_mul, ← Tr_mul]
  have hF := foldl_unitary (List.ofFn (reuseStage (s := s) S)) 1
    (fun U hU => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hU
      exact stage_unitary S hS1 hS2 l)
    ⟨by simp, by simp⟩
  rw [hF.1, hF.2, Tr_one]
  exact ⟨rfl, rfl⟩

/-! ### Part F: input and output isometries -/

def BI (p c : ℕ) {s : ℕ} (j : Fin s) :
    Matrix (ReuseSpace s p c × Fin s) (ReuseSpace s p c) ℂ :=
  fun x y => if x.2 = j ∧ x.1 = y then 1 else 0

lemma BD_mul_BI {s : ℕ} (M : Op (ReuseSpace s p c)) (j : Fin s) :
    Matrix.blockDiagonal (fun _ : Fin s => M) * BI p c j = BI p c j * M := by
  ext ⟨x, j1⟩ y
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, BI]
  by_cases h : j1 = j
  · subst h
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · have : ∀ x' : ReuseSpace s p c, ∀ j2 : Fin s, (if j1 = j2 then M x x' else 0) *
        (if j2 = j ∧ x' = y then (1 : ℂ) else 0) = 0 := by
      intro x' j2
      by_cases h2 : j1 = j2
      · subst h2; simp [h]
      · simp [h2]
    simp [this, h]

lemma BI_orth {s : ℕ} (i j : Fin s) :
    (BI p c i)ᴴ * BI p c j = if i = j then 1 else 0 := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, BI]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [Matrix.one_apply]
    by_cases hy : y = y'
    · subst hy; simp [ite_and, Finset.sum_ite_eq']
    · rw [if_neg hy]
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro j' _
      by_cases h1 : j' = i ∧ x = y
      · rw [if_pos h1, if_neg]
        · simp
        · rintro ⟨_, h3⟩; exact hy (h1.2.symm.trans h3)
      · rw [if_neg h1]; simp
  · rw [if_neg hij, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro j' _
    by_cases h1 : j' = i ∧ x = y
    · rw [if_pos h1, if_neg]
      · simp
      · rintro ⟨h3, _⟩; exact hij (h1.1.symm.trans h3)
    · rw [if_neg h1]; simp

lemma compress {s : ℕ} (α β : Fin s → ℂ) (u : Fin s → Matrix (ReuseSpace s p c) (Fin p) ℂ)
    (M : Op (ReuseSpace s p c)) :
    (∑ i, α i • (BI p c i * u i))ᴴ * Matrix.blockDiagonal (fun _ : Fin s => M) *
        (∑ j, β j • (BI p c j * u j)) =
      ∑ i, (star (α i) * β i) • ((u i)ᴴ * M * u i) := by
  have hterm : ∀ i j, (α i • (BI p c i * u i))ᴴ * Matrix.blockDiagonal (fun _ : Fin s => M) *
      (β j • (BI p c j * u j)) =
      if i = j then (star (α i) * β i) • ((u i)ᴴ * M * u i) else 0 := by
    intro i j
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have e : (u i)ᴴ * (BI p c i)ᴴ * Matrix.blockDiagonal (fun _ : Fin s => M) *
        (BI p c j * u j) = (u i)ᴴ * ((BI p c i)ᴴ * BI p c j) * M * u j := by
      rw [Matrix.mul_assoc ((u i)ᴴ * (BI p c i)ᴴ), ← Matrix.mul_assoc _ (BI p c j), BD_mul_BI]
      simp only [Matrix.mul_assoc]
    rw [e, BI_orth]
    split_ifs with h
    · subst h; rw [Matrix.mul_one]
    · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum]
  simp only [hterm]
  rw [Finset.sum_ite_eq]
  simp

lemma uvecH_uvec (N k : ℕ) (hk : k ≤ N) :
    (uvec (p := p) (c := c) N k)ᴴ * uvec (p := p) (c := c) N k = (k : ℂ) • 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, uvec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [star_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have h1 : ∀ (l : Fin N) (x : Fin p),
      star (if l.val < k ∧ x = a then (1 : ℂ) else 0) * (if l.val < k ∧ x = b then 1 else 0) =
        if l.val < k ∧ x = a ∧ a = b then 1 else 0 := by
    intro l x
    by_cases hl : l.val < k <;> by_cases hx : x = a <;> by_cases hab : a = b <;>
      simp [hl, hx, hab]
  simp only [h1]
  have h2 : ∀ l : Fin N, (∑ x : Fin p, if l.val < k ∧ x = a ∧ a = b then (1 : ℂ) else 0) =
      if l.val < k then (if a = b then 1 else 0) else 0 := by
    intro l
    by_cases hl : l.val < k <;> by_cases hab : a = b <;> simp [hl, hab]
  simp only [h2]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < k then (if a = b then (1 : ℂ) else 0) else 0) N,
    sum_range_filter N k hk]
  simp


/-! ### Part G: coefficients -/

section coeffs
variable {s : ℕ}

def rr (lam : Fin s → ℂ) (j : Fin s) : ℝ :=
  Real.sqrt (‖lam j‖ / lcuNormalization lam) / Real.sqrt ((j.val : ℝ) + 1)

def ph (lam : Fin s → ℂ) (j : Fin s) : ℂ := Complex.exp (Complex.arg (lam j) * Complex.I)

def BinW (p c : ℕ) (lam : Fin s → ℂ) : Matrix (ReuseSpace s p c × Fin s) (Fin p) ℂ :=
  ∑ j, ((rr lam j : ℝ) : ℂ) • (BI p c j * uvec (p := p) (c := c) s (j.val + 1))

def BoutW (p c : ℕ) (lam : Fin s → ℂ) : Matrix (ReuseSpace s p c × Fin s) (Fin p) ℂ :=
  ∑ j, (star (ph lam j) * ((rr lam j : ℝ) : ℂ)) •
    (BI p c j * uvec (p := p) (c := c) s (j.val + 1))

lemma Lam_pos (lam : Fin s → ℂ) (hlam : ∑ j, lam j = 1) : 0 < lcuNormalization lam := by
  unfold lcuNormalization
  by_contra h
  push Not at h
  have hz : ∀ j, lam j = 0 := by
    intro j
    have hle : ‖lam j‖ ≤ ∑ j, ‖lam j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (lam j)) (Finset.mem_univ j)
    exact norm_eq_zero.mp (le_antisymm (hle.trans h) (norm_nonneg _))
  rw [Finset.sum_eq_zero (fun j _ => hz j)] at hlam
  exact zero_ne_one hlam

lemma rr_sq (lam : Fin s → ℂ) (hΛ : 0 < lcuNormalization lam) (j : Fin s) :
    (rr lam j)^2 * ((j.val : ℝ) + 1) = ‖lam j‖ / lcuNormalization lam := by
  unfold rr
  rw [div_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hΛ.le), Real.sq_sqrt (by positivity)]
  field_simp

lemma ph_norm (lam : Fin s → ℂ) (j : Fin s) : star (ph lam j) * ph lam j = 1 := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, map_mul, Complex.conj_I]

lemma sum_ratio (lam : Fin s → ℂ) (hΛ : 0 < lcuNormalization lam) :
    ∑ j, (((‖lam j‖ / lcuNormalization lam : ℝ)) : ℂ) = 1 := by
  rw [← Complex.ofReal_sum, ← Finset.sum_div]
  unfold lcuNormalization at hΛ ⊢
  rw [div_self hΛ.ne']
  simp

lemma gram_coeff (lam : Fin s → ℂ) (hΛ : 0 < lcuNormalization lam) (j : Fin s) :
    star ((rr lam j : ℝ) : ℂ) * ((rr lam j : ℝ) : ℂ) * (((j.val + 1 : ℕ) : ℂ)) =
      (((‖lam j‖ / lcuNormalization lam : ℝ)) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← rr_sq lam hΛ j]
  push_cast
  ring

lemma BinW_isom (lam : Fin s → ℂ) (hΛ : 0 < lcuNormalization lam) :
    (BinW p c lam)ᴴ * BinW p c lam = 1 := by
  have h := compress (p := p) (c := c) (fun j => ((rr lam j : ℝ) : ℂ))
    (fun j => ((rr lam j : ℝ) : ℂ)) (fun j => uvec (p := p) (c := c) s (j.val + 1)) 1
  rw [show (fun _ : Fin s => (1 : Op (ReuseSpace s p c))) = 1 from rfl, Matrix.blockDiagonal_one,
    Matrix.mul_one] at h
  unfold BinW
  rw [h]
  simp only [Matrix.mul_one]
  rw [Finset.sum_congr rfl (fun j _ => by rw [uvecH_uvec s (j.val + 1) (by omega), smul_smul,
    gram_coeff lam hΛ j]), ← Finset.sum_smul, sum_ratio lam hΛ, one_smul]

lemma BoutW_isom (lam : Fin s → ℂ) (hΛ : 0 < lcuNormalization lam) :
    (BoutW p c lam)ᴴ * BoutW p c lam = 1 := by
  have h := compress (p := p) (c := c) (fun j => star (ph lam j) * ((rr lam j : ℝ) : ℂ))
    (fun j => star (ph lam j) * ((rr lam j : ℝ) : ℂ))
    (fun j => uvec (p := p) (c := c) s (j.val + 1)) 1
  rw [show (fun _ : Fin s => (1 : Op (ReuseSpace s p c))) = 1 from rfl, Matrix.blockDiagonal_one,
    Matrix.mul_one] at h
  unfold BoutW
  rw [h]
  simp only [Matrix.mul_one]
  have hc : ∀ j : Fin s, star (star (ph lam j) * ((rr lam j : ℝ) : ℂ)) *
      (star (ph lam j) * ((rr lam j : ℝ) : ℂ)) * (((j.val + 1 : ℕ) : ℂ)) =
      (((‖lam j‖ / lcuNormalization lam : ℝ)) : ℂ) := by
    intro j
    rw [← gram_coeff lam hΛ j, star_mul, star_star]
    have := ph_norm lam j
    calc star ((rr lam j : ℝ) : ℂ) * ph lam j * (star (ph lam j) * ((rr lam j : ℝ) : ℂ)) *
          (((j.val + 1 : ℕ) : ℂ))
        = (star (ph lam j) * ph lam j) * (star ((rr lam j : ℝ) : ℂ) * ((rr lam j : ℝ) : ℂ) *
          (((j.val + 1 : ℕ) : ℂ))) := by ring
      _ = _ := by rw [this, one_mul]
  rw [Finset.sum_congr rfl (fun j _ => by rw [uvecH_uvec s (j.val + 1) (by omega), smul_smul,
    hc j]), ← Finset.sum_smul, sum_ratio lam hΛ, one_smul]

lemma compress_coeff (lam : Fin s → ℂ) (hΛ : 0 < lcuNormalization lam) (j : Fin s) :
    star (star (ph lam j) * ((rr lam j : ℝ) : ℂ)) * ((rr lam j : ℝ) : ℂ) =
      ((lcuNormalization lam : ℂ))⁻¹ * (lam j * (((j.val + 1 : ℕ) : ℂ))⁻¹) := by
  rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  have h1 : ((rr lam j : ℝ) : ℂ) * ((rr lam j : ℝ) : ℂ) =
      (((‖lam j‖ / lcuNormalization lam : ℝ)) : ℂ) * (((j.val + 1 : ℕ) : ℂ))⁻¹ := by
    have := rr_sq lam hΛ j
    have hj : ((j.val : ℝ) + 1) ≠ 0 := by positivity
    rw [← Complex.ofReal_mul, ← this]
    push_cast
    field_simp
  have h2 := Complex.norm_mul_exp_arg_mul_I (lam j)
  calc ((rr lam j : ℝ) : ℂ) * ph lam j * ((rr lam j : ℝ) : ℂ)
      = ph lam j * (((rr lam j : ℝ) : ℂ) * ((rr lam j : ℝ) : ℂ)) := by ring
    _ = ph lam j * ((((‖lam j‖ / lcuNormalization lam : ℝ)) : ℂ) *
          (((j.val + 1 : ℕ) : ℂ))⁻¹) := by rw [h1]
    _ = ((lcuNormalization lam : ℂ))⁻¹ * ((((‖lam j‖ : ℝ) : ℂ) * ph lam j) *
          (((j.val + 1 : ℕ) : ℂ))⁻¹) := by push_cast; ring
    _ = _ := by unfold ph; rw [h2]

end coeffs

end L8

theorem solution (i p c s : ℕ) (hs : 0 < s)
    (Vin : Matrix (Fin p) (Fin i) ℂ) (hVin : Vinᴴ * Vin = 1)
    (lam : Fin s → ℂ) (hlam : ∑ j, lam j = 1) :
    ∃ (w : ℕ) (gates : List (ReuseGate w (p+c)))
      (Bin Bout : Matrix (Fin w) (Fin p) ℂ),
      Binᴴ * Bin = 1 ∧ Boutᴴ * Bout = 1 ∧ reuseQueryCount gates ≤ s ∧
      ∀ (S : Op (Sum (Fin p) (Fin c))) (hS : LindbladQueryOptimal.Simulation.unitary S)
        (V : Matrix (Fin p) (Fin i) ℂ) (Γ : Matrix (Fin c) (Fin i) ℂ),
        Vᴴ * V = 1 →
        S * Matrix.fromRows Vin Γ = Matrix.fromRows V Γ →
        let P := lcuReuse lam S
        let Λ := lcuNormalization lam
        let U := reuseProgramMatrix gates (numberedTransducer S)
        let SPC : Matrix (Fin p) (Fin c) ℂ := fun x y => S (.inl x) (.inr y)
        let SCC : Op (Fin c) := fun x y => S (.inr x) (.inr y)
        0 < Λ ∧ LindbladQueryOptimal.Simulation.unitary U ∧ Boutᴴ * U * Bin = (Λ : ℂ)⁻¹ • P ∧
        (Bin * Vin)ᴴ * (Bin * Vin) = 1 ∧
        Boutᴴ * U * (Bin * Vin) = (Λ : ℂ)⁻¹ • (P * Vin) ∧
        V - P * Vin = SPC * reuseErrorPolynomial lam SCC * Γ := by
  have hΛ := L8.Lam_pos lam hlam
  have hBin := L8.BinW_isom (p := p) (c := c) lam hΛ
  have hBout := L8.BoutW_isom (p := p) (c := c) lam hΛ
  have hBin' : ((L8.BinW p c lam).submatrix (L8.eqv s p c) id)ᴴ *
      (L8.BinW p c lam).submatrix (L8.eqv s p c) id = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hBin, Matrix.submatrix_id_id]
  refine ⟨Fintype.card (ReuseSpace s p c × Fin s), L8.gates s p c,
    (L8.BinW p c lam).submatrix (L8.eqv s p c) id,
    (L8.BoutW p c lam).submatrix (L8.eqv s p c) id, hBin', ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hBout, Matrix.submatrix_id_id]
  · rw [L8.count_gates]
  · intro S hS V Γ _ hSV
    intro P Λ U SPC SCC
    obtain ⟨hS1, hS2⟩ := hS
    have hSb : S * Matrix.fromRows Vin Γ = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂
        S.toBlocks₂₁ S.toBlocks₂₂ * Matrix.fromRows Vin Γ := by
      rw [Matrix.fromBlocks_toBlocks]
    rw [hSb, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_ext_iff] at hSV
    obtain ⟨h1, h2⟩ := hSV
    have hcomp : ((L8.BoutW p c lam).submatrix (L8.eqv s p c) id)ᴴ * U *
        (L8.BinW p c lam).submatrix (L8.eqv s p c) id = (Λ : ℂ)⁻¹ • P := by
      change ((L8.BoutW p c lam).submatrix (L8.eqv s p c) id)ᴴ *
          reuseProgramMatrix (L8.gates s p c) (numberedTransducer S) *
          (L8.BinW p c lam).submatrix (L8.eqv s p c) id =
        ((lcuNormalization lam : ℝ) : ℂ)⁻¹ • lcuReuse lam S
      rw [L8.program_matrix]
      unfold L8.Tr
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_id_id]
      unfold L8.BoutW L8.BinW
      rw [L8.compress]
      unfold lcuReuse
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [L8.closed_form S s (j.val + 1) (by omega), L8.reuseBlock_eq S (j.val + 1) (by omega),
        smul_smul, smul_smul, L8.compress_coeff lam hΛ j]
      push_cast
      ring_nf
    refine ⟨hΛ, L8.program_unitary S hS1 hS2 s, hcomp, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Vin, hBin',
        Matrix.one_mul, hVin]
    · rw [← Matrix.mul_assoc, hcomp, Matrix.smul_mul]
    · exact L8.lcu_error S lam hlam Vin V Γ h1 h2
