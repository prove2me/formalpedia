-- Prove2me | solution 1 for CollectiveDFS.dfs_finrank
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:03:07.544652+00:00
-- url     : https://prove2.me/submissions/30dd7665-e3f4-4788-a971-ccb7480b3e8f

import Mathlib
import Definitions.hex_0b.hex_7e.Def_CollectiveDFS_dfs
import Definitions.hex_7d.hex_b9.Def_CollectiveDFS_LegalJ
import Definitions.hex_99.hex_d5.Def_CollectiveDFS_LegalM
import Theorems.hex_a0.hex_fc.Thm_CollectiveDFS_path_basis

open QAlgorithms CollectiveDFS

/-! ### Part 1: Hermiticity and orthogonality of `spinSector` and `szEigenspace` -/

private lemma pauli_isHermitian (α : Fin 3) : (pauli α).IsHermitian := by
  fin_cases α <;>
  · ext a b
    cases a <;> cases b <;>
      simp [Matrix.conjTranspose_apply, pauli, pauliX, pauliY, pauliZ]

private lemma onWire_isHermitian {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (onWire i A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onWire, Matrix.of_apply]
  have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hentry := congrFun (congrFun hA (x i)) (y i)
    simpa [Matrix.conjTranspose_apply] using hentry
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma partialS_isHermitian (n k : ℕ) (α : Fin 3) :
    (partialS n k α).IsHermitian := by
  unfold partialS
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => onWire_isHermitian i (pauli_isHermitian α)

private lemma partialCasimir_isHermitian (n k : ℕ) :
    (partialCasimir n k).IsHermitian := by
  unfold partialCasimir
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, partialS_isHermitian n k α]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v = v := by
  ext x
  simp [Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin A.conjTranspose v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma ker_sub_real_smul_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) :
    LinearMap.ker (Matrix.toEuclideanLin (M - (μ₁ : ℂ) • (1 : Matrix ι ι ℂ))) ⟂
      LinearMap.ker (Matrix.toEuclideanLin (M - (μ₂ : ℂ) • (1 : Matrix ι ι ℂ))) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  simp only [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, sub_eq_zero] at hu hv
  have h1 : inner ℂ (Matrix.toEuclideanLin M u) v = inner ℂ u (Matrix.toEuclideanLin M v) := by
    rw [inner_toEuclideanLin_left, hM]
  rw [hu, hv, inner_smul_left, inner_smul_right] at h1
  simp only [Complex.conj_ofReal] at h1
  have hsub : ((μ₁ : ℂ) - (μ₂ : ℂ)) * inner ℂ u v = 0 := by linear_combination h1
  have hneC : (μ₁ : ℂ) - (μ₂ : ℂ) ≠ 0 := by
    intro h
    apply hne
    exact Complex.ofReal_injective (sub_eq_zero.mp h)
  exact (mul_eq_zero.mp hsub).resolve_left hneC

private lemma casimirEig_injective :
    Function.Injective (fun j2 : ℕ => ((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1)) := by
  intro a b hab
  have hfactor : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 2) = 0 := by linarith
  have hpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) + 2 := by positivity
  have hsub : (a : ℝ) - (b : ℝ) = 0 := (mul_eq_zero.mp hfactor).resolve_right hpos.ne'
  exact Nat.cast_injective (sub_eq_zero.mp hsub)

private lemma spinSector_orthogonal (n j2 j2' : ℕ) (hne : j2 ≠ j2') :
    spinSector n j2 ⟂ spinSector n j2' := by
  unfold spinSector casimirEigenspace
  have h1 : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) =
      ((((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (((j2' : ℂ) / 2) * ((j2' : ℂ) / 2 + 1)) =
      ((((j2' : ℝ) / 2) * ((j2' : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2]
  exact ker_sub_real_smul_orthogonal (partialCasimir_isHermitian n n)
    (fun h => hne (casimirEig_injective h))

private lemma szEigenspace_orthogonal (n : ℕ) (m2 m2' : ℤ) (hne : m2 ≠ m2') :
    szEigenspace n m2 ⟂ szEigenspace n m2' := by
  unfold szEigenspace
  have hH : ((1 / 2 : ℂ) • partialS n n 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hhalf, partialS_isHermitian n n 2]
  have h1 : ((m2 : ℂ) / 2) = (((m2 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((m2' : ℂ) / 2) = (((m2' : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2]
  refine ker_sub_real_smul_orthogonal hH fun h => hne ?_
  have h' : (m2 : ℝ) = (m2' : ℝ) := by linarith
  exact Int.cast_injective h'

private lemma finrank_biSup_of_pairwise_orthogonal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s : Finset α) (f : α → Submodule ℂ (EuclideanSpace ℂ ι))
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a ⟂ f b) :
    Module.finrank ℂ ↥(⨆ a ∈ s, f a) = ∑ a ∈ s, Module.finrank ℂ ↥(f a) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ x ∈ insert a s, f x) = f a ⊔ ⨆ b ∈ s, f b := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun b (_ : b ∈ s) => f b) x hxs) le_sup_right
      · refine sup_le (le_iSup₂ (f := fun x (_ : x ∈ insert a s) => f x) a (Finset.mem_insert_self a s)) ?_
        refine iSup₂_le fun b hb =>
          le_iSup₂ (f := fun x (_ : x ∈ insert a s) => f x) b (Finset.mem_insert_of_mem hb)
    rw [hsup]
    have hdisj : Disjoint (f a) (⨆ b ∈ s, f b) := by
      have horth_a : f a ⟂ (⨆ b ∈ s, f b) := by
        rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
        refine iSup₂_le fun b hb => ?_
        have hba : a ≠ b := fun h => ha (h ▸ hb)
        have h := horth a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hba
        exact Submodule.isOrtho_iff_le.mp h.symm
      exact horth_a.disjoint
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ b ∈ s, f b)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    rw [hsum, ih (fun x hx y hy hxy =>
      horth x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]

/-! ### Part 2: Path counting and the ballot degeneracy formula -/

private def snocPath {n : ℕ} (q : Fin n → ℕ) (v : ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) q v

private lemma snocPath_last {n : ℕ} (q : Fin n → ℕ) (v : ℕ) :
    snocPath q v (Fin.last n) = v := by simp [snocPath]

private lemma snocPath_castSucc {n : ℕ} (q : Fin n → ℕ) (v : ℕ) (i : Fin n) :
    snocPath q v i.castSucc = q i := by simp [snocPath]

private lemma init_snocPath {n : ℕ} (q : Fin n → ℕ) (v : ℕ) :
    Fin.init (snocPath q v) = q := by
  ext i; simp [Fin.init, snocPath_castSucc]

private lemma isPath_le {n : ℕ} {p : Fin n → ℕ} (hp : IsPath p) :
    ∀ k : Fin n, p k ≤ (k : ℕ) + 1 := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 := hp.1 (by omega)
    dsimp; omega
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := hp.2 ⟨k, by omega⟩ hk
    dsimp at hprev hstep ⊢
    rcases hstep with h1 | h2 <;> omega

private lemma isPath_mod2 {n : ℕ} {p : Fin n → ℕ} (hp : IsPath p) :
    ∀ k : Fin n, p k % 2 = ((k : ℕ) + 1) % 2 := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 := hp.1 (by omega)
    dsimp; omega
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := hp.2 ⟨k, by omega⟩ hk
    dsimp at hprev hstep ⊢
    rcases hstep with h1 | h2 <;> omega

private lemma isPath_end_legalJ {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} (hp : IsPath p) :
    LegalJ n (p ⟨n - 1, by omega⟩) := by
  have hle := isPath_le hp ⟨n - 1, by omega⟩
  have hmod := isPath_mod2 hp ⟨n - 1, by omega⟩
  dsimp at hle hmod
  exact ⟨by omega, by omega⟩

private noncomputable def validPaths (n : ℕ) : Finset (Fin n → ℕ) :=
  letI := Classical.decPred (IsPath (n := n))
  (Fintype.piFinset (fun _ : Fin n => Finset.range (n + 1))).filter IsPath

private lemma mem_validPaths {n : ℕ} {p : Fin n → ℕ} :
    p ∈ validPaths n ↔ IsPath p := by
  classical
  unfold validPaths
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hp k
  have := isPath_le hp k
  omega

private noncomputable def pathsEnding (n : ℕ) (hn : 1 ≤ n) (j2 : ℕ) : Finset (Fin n → ℕ) :=
  (validPaths n).filter (fun p => p ⟨n - 1, by omega⟩ = j2)

private def legalJs (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun j2 => j2 ≤ n ∧ j2 % 2 = n % 2)

private lemma mem_legalJs {n j2 : ℕ} : j2 ∈ legalJs n ↔ LegalJ n j2 := by
  simp only [legalJs, Finset.mem_filter, Finset.mem_range, LegalJ]
  omega

private def legalMs (j2 : ℕ) : Finset ℤ :=
  (Finset.range (j2 + 1)).image (fun r : ℕ => (j2 : ℤ) - 2 * (r : ℤ))

private lemma card_legalMs (j2 : ℕ) : (legalMs j2).card = j2 + 1 := by
  unfold legalMs
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (j2 + 1)
  · intro a b hab
    have : (a : ℤ) = (b : ℤ) := by linarith
    exact Int.ofNat.inj this

private lemma mem_legalMs {j2 : ℕ} {m2 : ℤ} : m2 ∈ legalMs j2 ↔ LegalM j2 m2 := by
  simp only [legalMs, Finset.mem_image, Finset.mem_range, LegalM]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, ⟨r, by ring⟩⟩
    rw [abs_le]
    omega
  · rintro ⟨habs, ⟨k, hk⟩⟩
    rw [abs_le] at habs
    have hk0 : 0 ≤ k := by omega
    refine ⟨k.toNat, ?_, ?_⟩ <;> omega

private lemma isPath_snocPath_iff {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℕ) (v : ℕ) :
    IsPath (snocPath q v) ↔ IsPath q ∧ (v = q ⟨n - 1, by omega⟩ + 1 ∨ v + 1 = q ⟨n - 1, by omega⟩) := by
  constructor
  · intro hp
    refine ⟨⟨fun h0 => ?_, fun j hj => ?_⟩, ?_⟩
    · have h0' := hp.1 (by omega)
      have hcast : (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, h0⟩ : Fin n).castSucc := rfl
      rw [hcast, snocPath_castSucc] at h0'
      exact h0'
    · have h1 := hp.2 j.castSucc (by simp)
      have hc1 : (⟨(j.castSucc : ℕ) + 1, by simp⟩ : Fin (n + 1)) =
          (⟨(j : ℕ) + 1, hj⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hc1, snocPath_castSucc, snocPath_castSucc] at h1
      exact h1
    · have h := hp.2 ⟨n - 1, by omega⟩ (by dsimp; omega)
      have h1 : (⟨(⟨n - 1, by omega⟩ : Fin (n + 1)).1 + 1, by dsimp; omega⟩ : Fin (n + 1)) =
          Fin.last n := Fin.ext (by dsimp; omega)
      have h2 : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).castSucc := rfl
      have hs1 : snocPath q v ⟨(⟨n - 1, by omega⟩ : Fin (n + 1)).1 + 1, by dsimp; omega⟩ = v := by
        rw [h1, snocPath_last]
      have hs2 : snocPath q v ⟨n - 1, by omega⟩ = q ⟨n - 1, by omega⟩ := by
        rw [h2, snocPath_castSucc]
      rwa [hs1, hs2] at h
  · rintro ⟨hq, hv⟩
    refine ⟨fun h0 => ?_, fun idx hidx => ?_⟩
    · have hcast : (⟨0, h0⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
      rw [hcast, snocPath_castSucc]
      exact hq.1 (by omega)
    · by_cases hlt : (idx : ℕ) + 1 < n
      · have hs1 : snocPath q v idx = q ⟨(idx : ℕ), by omega⟩ := by
          have h1 : idx = (⟨(idx : ℕ), by omega⟩ : Fin n).castSucc := Fin.ext rfl
          conv_lhs => rw [h1]
          exact snocPath_castSucc q v _
        have hs2 : snocPath q v ⟨(idx : ℕ) + 1, hidx⟩ = q ⟨(idx : ℕ) + 1, hlt⟩ := by
          have h2 : (⟨(idx : ℕ) + 1, hidx⟩ : Fin (n + 1)) =
              (⟨(idx : ℕ) + 1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
          rw [h2, snocPath_castSucc]
        rw [hs1, hs2]
        exact hq.2 ⟨(idx : ℕ), by omega⟩ hlt
      · have hidx_eq : (idx : ℕ) = n - 1 := by omega
        have hs1 : snocPath q v idx = q ⟨n - 1, by omega⟩ := by
          have h1 : idx = (⟨n - 1, by omega⟩ : Fin n).castSucc := Fin.ext (by simp [hidx_eq])
          conv_lhs => rw [h1]
          exact snocPath_castSucc q v _
        have hs2 : snocPath q v ⟨(idx : ℕ) + 1, hidx⟩ = v := by
          have h2 : (⟨(idx : ℕ) + 1, hidx⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [hidx_eq]; omega)
          rw [h2, snocPath_last]
        rw [hs1, hs2]
        exact hv

private lemma pathsEnding_card_succ_zero {n : ℕ} (hn : 1 ≤ n) :
    (pathsEnding (n + 1) (by omega) 0).card = (pathsEnding n hn 1).card := by
  refine Finset.card_bij (fun p _ => Fin.init p) ?_ ?_ ?_
  · intro p hp
    simp only [pathsEnding, Finset.mem_filter, mem_validPaths] at hp ⊢
    have hsn : p = snocPath (Fin.init p) (p (Fin.last n)) := (Fin.snoc_init_self p).symm
    have hlast : p (Fin.last n) = 0 := by
      have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [← this]; exact hp.2
    rw [hsn, hlast, isPath_snocPath_iff hn] at hp
    exact ⟨hp.1.1, by omega⟩
  · intro a ha b hb hab
    simp only [pathsEnding, Finset.mem_filter] at ha hb
    have ha_last : a (Fin.last n) = 0 := by
      have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [← this]; exact ha.2
    have hb_last : b (Fin.last n) = 0 := by
      have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [← this]; exact hb.2
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, hab, ha_last, hb_last]
  · intro q hq
    simp only [pathsEnding, Finset.mem_filter, mem_validPaths] at hq
    refine ⟨snocPath q 0, ?_, init_snocPath q 0⟩
    simp only [pathsEnding, Finset.mem_filter, mem_validPaths]
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [isPath_snocPath_iff hn, hlast, snocPath_last]
    exact ⟨⟨hq.1, Or.inr (by omega)⟩, rfl⟩

private lemma pathsEnding_card_succ_pos {n j2 : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j2) :
    (pathsEnding (n + 1) (by omega) j2).card =
      (pathsEnding n hn (j2 - 1)).card + (pathsEnding n hn (j2 + 1)).card := by
  classical
  have hdisj : Disjoint (pathsEnding n hn (j2 - 1)) (pathsEnding n hn (j2 + 1)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [pathsEnding, Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun p _ => Fin.init p) ?_ ?_ ?_
  · intro p hp
    simp only [pathsEnding, Finset.mem_filter, mem_validPaths, Finset.mem_union] at hp ⊢
    have hsn : p = snocPath (Fin.init p) (p (Fin.last n)) := (Fin.snoc_init_self p).symm
    have hlast : p (Fin.last n) = j2 := by
      have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [← this]; exact hp.2
    rw [hsn, hlast, isPath_snocPath_iff hn] at hp
    rcases hp.1.2 with h1 | h2
    · left; exact ⟨hp.1.1, by omega⟩
    · right; exact ⟨hp.1.1, by omega⟩
  · intro a ha b hb hab
    simp only [pathsEnding, Finset.mem_filter] at ha hb
    have ha_last : a (Fin.last n) = j2 := by
      have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [← this]; exact ha.2
    have hb_last : b (Fin.last n) = j2 := by
      have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [← this]; exact hb.2
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, hab, ha_last, hb_last]
  · intro q hq
    simp only [pathsEnding, Finset.mem_filter, mem_validPaths, Finset.mem_union] at hq
    refine ⟨snocPath q j2, ?_, init_snocPath q j2⟩
    simp only [pathsEnding, Finset.mem_filter, mem_validPaths]
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [isPath_snocPath_iff hn, hlast, snocPath_last]
    rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exact ⟨⟨hq1, Or.inl (by omega)⟩, rfl⟩
    · exact ⟨⟨hq1, Or.inr (by omega)⟩, rfl⟩

private lemma pathsEnding_card_eq_zero_of_gt {n j2 : ℕ} (hn : 1 ≤ n) (hgt : n < j2) :
    (pathsEnding n hn j2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [pathsEnding, Finset.mem_filter, mem_validPaths] at hp
  have := isPath_le hp.1 ⟨n - 1, by omega⟩
  omega

private lemma pathsEnding_ballot :
    ∀ n : ℕ, (hn : 1 ≤ n) → ∀ j2 : ℕ, LegalJ n j2 →
      (pathsEnding n hn j2).card * (((n + j2) / 2 + 1).factorial * ((n - j2) / 2).factorial) =
        (j2 + 1) * n.factorial := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro j2 hj
      have hj1 : j2 = 1 := by rcases hj with ⟨h1, h2⟩; omega
      subst hj1
      have huniq : pathsEnding 1 (by omega) 1 = {fun _ => 1} := by
        ext p
        simp only [pathsEnding, Finset.mem_filter, mem_validPaths, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, _⟩; ext i; fin_cases i; exact hp.1 (by omega)
        · rintro rfl; exact ⟨⟨fun _ => rfl, fun k hk => by omega⟩, rfl⟩
      rw [huniq, Finset.card_singleton]
      norm_num
    | succ k =>
      set n := k + 1
      change ∀ j2 : ℕ, LegalJ (n + 1) j2 →
        (pathsEnding (n + 1) (by omega) j2).card *
          (((n + 1 + j2) / 2 + 1).factorial * ((n + 1 - j2) / 2).factorial) =
        (j2 + 1) * (n + 1).factorial
      intro j2 hj
      rcases hj with ⟨hjle, hjmod⟩
      by_cases hj0 : j2 = 0
      · subst hj0
        rw [pathsEnding_card_succ_zero (by omega)]
        have hleg1 : LegalJ n 1 := ⟨by omega, by omega⟩
        have hih := ih (by omega) 1 hleg1
        set m := n / 2
        have hn_eq : n = 2 * m + 1 := by omega
        have he1 : (n + 1 + 0) / 2 + 1 = m + 2 := by omega
        have he2 : (n + 1 - 0) / 2 = m + 1 := by omega
        have hi1 : (n + 1) / 2 + 1 = m + 2 := by omega
        have hi2 : (n - 1) / 2 = m := by omega
        rw [he1, he2]
        rw [hi1, hi2] at hih
        calc (pathsEnding n (by omega) 1).card * ((m + 2).factorial * (m + 1).factorial)
            = (m + 1) * ((pathsEnding n (by omega) 1).card * ((m + 2).factorial * m.factorial)) := by
              rw [Nat.factorial_succ m]; ring
          _ = (m + 1) * ((1 + 1) * n.factorial) := by rw [hih]
          _ = (0 + 1) * (n + 1).factorial := by
              rw [Nat.factorial_succ n, hn_eq]; ring
      · by_cases hjtop : j2 = n + 1
        · subst hjtop
          rw [pathsEnding_card_succ_pos (by omega) (by omega)]
          rw [pathsEnding_card_eq_zero_of_gt (n := n) (j2 := n + 1 + 1) (by omega) (by omega), add_zero]
          have hlegn : LegalJ n n := ⟨le_rfl, rfl⟩
          have hih := ih (by omega) n hlegn
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub]
          have he1 : (n + 1 + (n + 1)) / 2 + 1 = n + 2 := by omega
          have he2 : (n + 1 - (n + 1)) / 2 = 0 := by omega
          have hi1 : (n + n) / 2 + 1 = n + 1 := by omega
          have hi2 : (n - n) / 2 = 0 := by omega
          rw [he1, he2]
          rw [hi1, hi2] at hih
          calc (pathsEnding n (by omega) n).card * ((n + 2).factorial * (0).factorial)
              = (n + 2) * ((pathsEnding n (by omega) n).card * ((n + 1).factorial * (0).factorial)) := by
                rw [Nat.factorial_succ (n + 1)]; ring
            _ = (n + 2) * ((n + 1) * n.factorial) := by rw [hih]
            _ = (n + 1 + 1) * (n + 1).factorial := by
                rw [Nat.factorial_succ n]
        · -- Interior case: `1 ≤ j2` and `j2 + 1 ≤ n`
          have hj_pos : 1 ≤ j2 := by omega
          have hj_lt : j2 + 1 ≤ n := by omega
          rw [pathsEnding_card_succ_pos (by omega) hj_pos]
          have hleg_minus : LegalJ n (j2 - 1) := ⟨by omega, by omega⟩
          have hleg_plus : LegalJ n (j2 + 1) := ⟨by omega, by omega⟩
          have hih1 := ih (by omega) (j2 - 1) hleg_minus
          have hih2 := ih (by omega) (j2 + 1) hleg_plus
          set a := (n + 1 + j2) / 2
          set b := (n + 1 - j2) / 2
          have ha_pos : 1 ≤ a := by omega
          have hb_pos : 1 ≤ b := by omega
          have hab_sum : a + b = n + 1 := by omega
          have hab_diff : a = b + j2 := by omega
          have h1_a : (n + (j2 - 1)) / 2 + 1 = a := by omega
          have h1_b : (n - (j2 - 1)) / 2 = b := by omega
          have h2_a : (n + (j2 + 1)) / 2 + 1 = a + 1 := by omega
          have h2_b : (n - (j2 + 1)) / 2 = b - 1 := by omega
          rw [h1_a, h1_b] at hih1
          rw [h2_a, h2_b] at hih2
          have hj_minus_1 : j2 - 1 + 1 = j2 := by omega
          rw [hj_minus_1] at hih1
          have hbfact : b.factorial = b * (b - 1).factorial := by
            obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
            rw [hb']
            simp [Nat.factorial_succ]
          calc ((pathsEnding n (by omega) (j2 - 1)).card + (pathsEnding n (by omega) (j2 + 1)).card) *
                ((a + 1).factorial * b.factorial)
              = (a + 1) * ((pathsEnding n (by omega) (j2 - 1)).card * (a.factorial * b.factorial)) +
                b * ((pathsEnding n (by omega) (j2 + 1)).card * ((a + 1).factorial * (b - 1).factorial)) := by
                rw [add_mul]
                congr 1
                · rw [Nat.factorial_succ a]; ring
                · rw [hbfact]; ring
            _ = (a + 1) * (j2 * n.factorial) + b * ((j2 + 1 + 1) * n.factorial) := by
                rw [hih1, hih2]
            _ = ((a + 1) * j2 + b * (j2 + 2)) * n.factorial := by ring
            _ = ((j2 + 1) * (n + 1)) * n.factorial := by
                congr 1
                have hcoeff : (a + 1) * j2 + b * (j2 + 2) = (j2 + 1) * (a + b) := by
                  rw [hab_diff]; ring
                rw [hcoeff, hab_sum]
            _ = (j2 + 1) * (n + 1).factorial := by
                rw [Nat.factorial_succ n]; ring

private lemma sum_validPaths_deg :
    ∀ n : ℕ, (hn : 1 ≤ n) →
      ∑ p ∈ validPaths n, (p ⟨n - 1, by omega⟩ + 1) = 2 ^ n := by
  classical
  intro n hn
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    cases m with
    | zero =>
      have huniq : validPaths 1 = {fun _ => 1} := by
        ext p
        rw [mem_validPaths, Finset.mem_singleton]
        constructor
        · intro hp; ext i; fin_cases i; exact hp.1 (by omega)
        · rintro rfl; exact ⟨fun _ => rfl, fun k hk => by omega⟩
      rw [huniq, Finset.sum_singleton]
      norm_num
    | succ k =>
      set n := k + 1
      have hmaps : ∀ p ∈ validPaths (n + 1), Fin.init p ∈ validPaths n := by
        intro p hp
        rw [mem_validPaths] at hp ⊢
        have hsn : p = snocPath (Fin.init p) (p (Fin.last n)) := (Fin.snoc_init_self p).symm
        rw [hsn, isPath_snocPath_iff (by omega)] at hp
        exact hp.1
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber : ∀ q ∈ validPaths n,
          ∑ p ∈ (validPaths (n + 1)).filter (fun p => Fin.init p = q),
            (p ⟨n + 1 - 1, by omega⟩ + 1) =
          2 * (q ⟨n - 1, by omega⟩ + 1) := by
        intro q hq
        rw [mem_validPaths] at hq
        set j2 := q ⟨n - 1, by omega⟩
        have hlast_idx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
        by_cases hj0 : j2 = 0
        · have hset : (validPaths (n + 1)).filter (fun p => Fin.init p = q) = {snocPath q 1} := by
            ext p
            simp only [Finset.mem_filter, mem_validPaths, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hinit⟩
              have hsn : p = snocPath q (p (Fin.last n)) := by
                rw [← hinit]; exact (Fin.snoc_init_self p).symm
              rw [hsn, isPath_snocPath_iff (by omega)] at hp
              have hv : p (Fin.last n) = 1 := by omega
              rw [hsn, hv]
            · rintro rfl
              rw [isPath_snocPath_iff (by omega)]
              exact ⟨⟨hq, Or.inl (by omega)⟩, init_snocPath q 1⟩
          rw [hset, Finset.sum_singleton, hlast_idx, snocPath_last, hj0]
        · have hset : (validPaths (n + 1)).filter (fun p => Fin.init p = q) =
              {snocPath q (j2 + 1), snocPath q (j2 - 1)} := by
            ext p
            simp only [Finset.mem_filter, mem_validPaths, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hinit⟩
              have hsn : p = snocPath q (p (Fin.last n)) := by
                rw [← hinit]; exact (Fin.snoc_init_self p).symm
              rw [hsn, isPath_snocPath_iff (by omega)] at hp
              rcases hp.2 with h1 | h2
              · left; rw [hsn, h1]
              · right; rw [hsn, show p (Fin.last n) = j2 - 1 by omega]
            · rintro (rfl | rfl)
              · rw [isPath_snocPath_iff (by omega)]
                exact ⟨⟨hq, Or.inl rfl⟩, init_snocPath q _⟩
              · rw [isPath_snocPath_iff (by omega)]
                exact ⟨⟨hq, Or.inr (by omega)⟩, init_snocPath q _⟩
          have hne : snocPath q (j2 + 1) ≠ snocPath q (j2 - 1) := by
            intro h
            have h1 := congrFun h (Fin.last n)
            rw [snocPath_last, snocPath_last] at h1
            omega
          rw [hset, Finset.sum_pair hne, hlast_idx, snocPath_last, snocPath_last]
          omega
      rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum, ih (by omega)]
      ring

/-! ### Part 3: Main theorem -/

theorem solution (n : ℕ) :
    (∀ j2 : ℕ, LegalJ n j2 → ∀ m2 : ℤ, LegalM j2 m2 →
      Module.finrank ℂ (dfs n j2 m2) * (((n + j2) / 2 + 1).factorial * ((n - j2) / 2).factorial) =
        (j2 + 1) * n.factorial) ∧
    (∀ j2 j2' : ℕ, LegalJ n j2 → LegalJ n j2' → j2 ≠ j2' →
      spinSector n j2 ⟂ spinSector n j2') ∧
    (⨆ (j2 : ℕ) (_ : LegalJ n j2), spinSector n j2) = ⊤ ∧
    (∀ m2 m2' : ℤ, m2 ≠ m2' → szEigenspace n m2 ⟂ szEigenspace n m2') ∧
    (∀ j2 : ℕ, LegalJ n j2 → (⨆ (m2 : ℤ) (_ : LegalM j2 m2), dfs n j2 m2) = spinSector n j2) := by
  have horth_spin : ∀ j2 j2' : ℕ, LegalJ n j2 → LegalJ n j2' → j2 ≠ j2' →
      spinSector n j2 ⟂ spinSector n j2' := fun j2 j2' _ _ hne => spinSector_orthogonal n j2 j2' hne
  have horth_sz : ∀ m2 m2' : ℤ, m2 ≠ m2' → szEigenspace n m2 ⟂ szEigenspace n m2' :=
    szEigenspace_orthogonal n
  cases n with
  | zero =>
    have hps0 : ∀ α : Fin 3, partialS 0 0 α = 0 := fun α => by
      ext x y; simp [partialS]
    have hcas0 : partialCasimir 0 0 = 0 := by
      simp [partialCasimir, hps0]
    have hspin0 : spinSector 0 0 = ⊤ := by
      simp [spinSector, casimirEigenspace, hcas0]
    have hsz0 : szEigenspace 0 0 = ⊤ := by
      simp [szEigenspace, hps0]
    have hdfs0 : dfs 0 0 0 = ⊤ := by
      simp [dfs, hspin0, hsz0]
    refine ⟨?_, horth_spin, ?_, horth_sz, ?_⟩
    · intro j2 hj m2 hm
      have hj0 : j2 = 0 := by rcases hj with ⟨h1, _⟩; omega
      subst hj0
      have hm0 : m2 = 0 := by rcases hm with ⟨h1, _⟩; rw [abs_le] at h1; omega
      subst hm0
      rw [hdfs0, finrank_top, finrank_euclideanSpace, Fintype.card_pi]
      norm_num
    · refine le_antisymm le_top ?_
      have hleg0 : LegalJ 0 0 := ⟨le_rfl, rfl⟩
      rw [← hspin0]
      exact le_iSup₂ (f := fun j2 (_ : LegalJ 0 j2) => spinSector 0 j2) 0 hleg0
    · intro j2 hj
      have hj0 : j2 = 0 := by rcases hj with ⟨h1, _⟩; omega
      subst hj0
      refine le_antisymm (iSup₂_le fun m2 _ => inf_le_left) ?_
      have hm0 : LegalM 0 0 := ⟨by simp, ⟨0, by ring⟩⟩
      rw [hspin0, ← hdfs0]
      exact le_iSup₂ (f := fun m2 (_ : LegalM 0 m2) => dfs 0 0 m2) 0 hm0
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := by omega
    obtain ⟨hpb_dim, hpb_orth, hpb_span⟩ := path_basis n hn
    have hdfs_eq_card : ∀ j2 : ℕ, LegalJ n j2 → ∀ m2 : ℤ, LegalM j2 m2 →
        Module.finrank ℂ (dfs n j2 m2) = (pathsEnding n hn j2).card := by
      intro j2 hj m2 hm
      have hspan_eq : dfs n j2 m2 = ⨆ p ∈ pathsEnding n hn j2, pathSpace p m2 := by
        rw [← hpb_span j2 hj m2 hm]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun p hp => ?_
          exact le_iSup₂ (f := fun q (_ : q ∈ pathsEnding n hn j2) => pathSpace q m2) p
            (Finset.mem_filter.mpr ⟨mem_validPaths.mpr hp.1, hp.2⟩)
        · refine iSup₂_le fun p hp => ?_
          simp only [pathsEnding, Finset.mem_filter, mem_validPaths] at hp
          exact le_iSup₂ (f := fun q (_ : IsPath q ∧ q ⟨n - 1, by omega⟩ = j2) => pathSpace q m2) p hp
      rw [hspan_eq, finrank_biSup_of_pairwise_orthogonal]
      · calc ∑ p ∈ pathsEnding n hn j2, Module.finrank ℂ (pathSpace p m2)
            = ∑ _p ∈ pathsEnding n hn j2, 1 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              simp only [pathsEnding, Finset.mem_filter, mem_validPaths] at hp
              exact hpb_dim p hp.1 m2 (hp.2.symm ▸ hm)
          _ = (pathsEnding n hn j2).card := by simp
      · intro p hp q hq hpq
        simp only [pathsEnding, Finset.mem_filter, mem_validPaths] at hp hq
        exact hpb_orth p q hp.1 hq.1 hpq m2
    -- Build the full family of `(j2, m2)` pairs and show their `dfs` spaces span `⊤`
    let pairs : Finset (ℕ × ℤ) :=
      (legalJs n).biUnion fun j2 => (legalMs j2).image (fun m2 => (j2, m2))
    have hmem_pairs : ∀ x : ℕ × ℤ, x ∈ pairs ↔ LegalJ n x.1 ∧ LegalM x.1 x.2 := by
      intro ⟨j2, m2⟩
      simp only [pairs, Finset.mem_biUnion, Finset.mem_image, mem_legalJs, mem_legalMs, Prod.mk.injEq]
      constructor
      · rintro ⟨j, hj, m', hm', rfl, rfl⟩; exact ⟨hj, hm'⟩
      · rintro ⟨hj, hm⟩; exact ⟨j2, hj, m2, hm, rfl, rfl⟩
    have horth_pairs : ∀ x ∈ pairs, ∀ y ∈ pairs, x ≠ y → dfs n x.1 x.2 ⟂ dfs n y.1 y.2 := by
      intro x _ y _ hxy
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
        exact (horth_sz x.2 y.2 h2).mono inf_le_right inf_le_right
      · exact (spinSector_orthogonal n x.1 y.1 h1).mono inf_le_left inf_le_left
    have hsum_finrank : ∑ x ∈ pairs, Module.finrank ℂ (dfs n x.1 x.2) = 2 ^ n := by
      rw [Finset.sum_biUnion]
      · calc ∑ j2 ∈ legalJs n, ∑ x ∈ (legalMs j2).image (fun m2 => (j2, m2)),
              Module.finrank ℂ (dfs n x.1 x.2)
            = ∑ j2 ∈ legalJs n, ∑ m2 ∈ legalMs j2, Module.finrank ℂ (dfs n j2 m2) := by
              refine Finset.sum_congr rfl fun j2 _ => ?_
              rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          _ = ∑ j2 ∈ legalJs n, (j2 + 1) * (pathsEnding n hn j2).card := by
              refine Finset.sum_congr rfl fun j2 hj2 => ?_
              have hj := mem_legalJs.mp hj2
              have hconst : ∀ m2 ∈ legalMs j2,
                  Module.finrank ℂ (dfs n j2 m2) = (pathsEnding n hn j2).card :=
                fun m2 hm2 => hdfs_eq_card j2 hj m2 (mem_legalMs.mp hm2)
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_legalMs, smul_eq_mul]
          _ = ∑ j2 ∈ legalJs n, ∑ p ∈ (validPaths n).filter (fun p => p ⟨n - 1, by omega⟩ = j2),
                (p ⟨n - 1, by omega⟩ + 1) := by
              refine Finset.sum_congr rfl fun j2 _ => ?_
              have hterm : ∀ p ∈ (validPaths n).filter (fun p => p ⟨n - 1, by omega⟩ = j2),
                  p ⟨n - 1, by omega⟩ + 1 = j2 + 1 := fun p hp => by
                rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
              rfl
          _ = ∑ p ∈ validPaths n, (p ⟨n - 1, by omega⟩ + 1) := by
              refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
              exact mem_legalJs.mpr (isPath_end_legalJ hn (mem_validPaths.mp hp))
          _ = 2 ^ n := sum_validPaths_deg n hn
      · intro j1 _ j2 _ hj12
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h⟩
        exact hj12 (congrArg Prod.fst h).symm
    have htop_pairs : (⨆ x ∈ pairs, dfs n x.1 x.2) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_biSup_of_pairwise_orthogonal pairs (fun x => dfs n x.1 x.2) horth_pairs,
        hsum_finrank, finrank_euclideanSpace, Fintype.card_pi]
      simp
    refine ⟨?_, horth_spin, ?_, horth_sz, ?_⟩
    · intro j2 hj m2 hm
      rw [hdfs_eq_card j2 hj m2 hm]
      exact pathsEnding_ballot n hn j2 hj
    · refine le_antisymm le_top ?_
      rw [← htop_pairs]
      refine iSup₂_le fun x hx => ?_
      have hj := ((hmem_pairs x).mp hx).1
      exact inf_le_left.trans (le_iSup₂ (f := fun j2 (_ : LegalJ n j2) => spinSector n j2) x.1 hj)
    · intro j2 hj
      refine le_antisymm (iSup₂_le fun m2 _ => inf_le_left) ?_
      intro ψ hψ
      set T : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
        ⨆ (m2 : ℤ) (_ : LegalM j2 m2), dfs n j2 m2
      set R : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
        ⨆ x ∈ pairs.filter (fun x => x.1 ≠ j2), dfs n x.1 x.2
      have hTR : T ⊔ R = ⊤ := by
        refine le_antisymm le_top ?_
        rw [← htop_pairs]
        refine iSup₂_le fun x hx => ?_
        by_cases h1 : x.1 = j2
        · refine le_trans ?_ le_sup_left
          have hm := ((hmem_pairs x).mp hx).2
          rw [h1] at hm ⊢
          exact le_iSup₂ (f := fun m2 (_ : LegalM j2 m2) => dfs n j2 m2) x.2 hm
        · refine le_trans ?_ le_sup_right
          exact le_iSup₂ (f := fun y (_ : y ∈ pairs.filter (fun z => z.1 ≠ j2)) => dfs n y.1 y.2)
            x (Finset.mem_filter.mpr ⟨hx, h1⟩)
      have hR_orth_spin : spinSector n j2 ⟂ R := by
        rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
        refine iSup₂_le fun x hx => ?_
        have hne : x.1 ≠ j2 := (Finset.mem_filter.mp hx).2
        have horth : spinSector n j2 ⟂ dfs n x.1 x.2 :=
          (spinSector_orthogonal n j2 x.1 (Ne.symm hne)).mono le_rfl inf_le_left
        exact Submodule.isOrtho_iff_le.mp horth.symm
      have hmem : ψ ∈ T ⊔ R := hTR.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨t, ht, r, hr, htr⟩
      have hT_le : T ≤ spinSector n j2 := iSup₂_le fun m2 _ => inf_le_left
      have ht_spin : t ∈ spinSector n j2 := hT_le ht
      have hr0 : r = 0 := by
        have h1 : inner ℂ ψ r = 0 := Submodule.isOrtho_iff_inner_eq.mp hR_orth_spin ψ hψ r hr
        have h2 : inner ℂ t r = 0 := Submodule.isOrtho_iff_inner_eq.mp hR_orth_spin t ht_spin r hr
        rw [← htr, inner_add_left, h2, zero_add] at h1
        exact inner_self_eq_zero.mp h1
      rw [← htr, hr0, add_zero]
      exact ht
