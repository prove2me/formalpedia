-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.L34.selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:42:31.486283+00:00
-- url     : https://prove2.me/submissions/3947afbc-71aa-4558-a6d1-ebe604422b3d

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction
import Definitions.hex_c6.hex_62.Def_ExplicitTensorBarrier694_Explicit_PolynomialFamily

open ExplicitTensorBarrier694.Explicit

namespace L34Sel

open Module

/-- Covectors vanishing on all blocks with index `≥ k` (so `G 0 = ⊥`, `G (i+1) = F_i`). -/
def G (N q k : ℕ) : Submodule ℂ (Fin N → ℂ) where
  carrier := {ψ | ∀ a : Fin N, k ≤ a.val / q → ψ a = 0}
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro x y hx hy a ha
    simp only [Pi.add_apply, hx a ha, hy a ha, add_zero]
  smul_mem' := by
    intro c x hx a ha
    simp only [Pi.smul_apply, hx a ha, smul_zero]

lemma G_zero (N q : ℕ) : G N q 0 = ⊥ := by
  ext ψ
  simp only [G, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    zero_le, true_imp_iff, Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h a => by rw [h]; rfl⟩

lemma G_top (m q : ℕ) (hq : 0 < q) : G (m * q) q m = ⊤ := by
  ext ψ
  simp only [G, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    Submodule.mem_top, iff_true]
  intro a ha
  exfalso
  have : a.val / q < m := (Nat.div_lt_iff_lt_mul hq).2 a.2
  omega

/-- Pigeonhole over the filtration. -/
lemma pigeonhole (m q s : ℕ) (hq : 0 < q) (hm : 0 < m) (hs : 0 < s)
    (W : Submodule ℂ (Fin (m * q) → ℂ)) (hW : finrank ℂ W = m * s) :
    ∃ i, i < m ∧ finrank ℂ (W ⊓ G (m * q) q i : Submodule ℂ _) + s ≤
      finrank ℂ (W ⊓ G (m * q) q (i + 1) : Submodule ℂ _) := by
  by_contra h
  push Not at h
  have key : ∀ k, k ≤ m → finrank ℂ (W ⊓ G (m * q) q k : Submodule ℂ _) ≤ k * (s - 1) := by
    intro k
    induction k with
    | zero => intro _; rw [G_zero, inf_bot_eq, finrank_bot]; simp
    | succ k ih =>
      intro hk
      have h1 := h k (by omega)
      have h2 := ih (by omega)
      have : (k + 1) * (s - 1) = k * (s - 1) + (s - 1) := by ring
      omega
  have := key m le_rfl
  rw [G_top m q hq, inf_top_eq, hW] at this
  have : m * s ≤ m * (s - 1) := this
  have : m * (s - 1) < m * s := Nat.mul_lt_mul_of_pos_left (by omega) hm
  omega

/-- A subspace of `Fin q → ℂ` contains vectors with prescribed distinct last nonzero
positions, normalized to have last nonzero entry `1`, as many as its dimension. -/
lemma pivots (q s : ℕ) (P : Submodule ℂ (Fin q → ℂ)) (hP : s ≤ finrank ℂ P) :
    ∃ (w : Fin s → Fin q → ℂ) (δ : Fin s → Fin q), Function.Injective δ ∧
      ∀ l, w l ∈ P ∧ w l (δ l) = 1 ∧ ∀ α, δ l < α → w l α = 0 := by
  classical
  let D : Finset (Fin q) := Finset.univ.filter
    (fun δ => ∃ v ∈ P, v δ ≠ 0 ∧ ∀ α, δ < α → v α = 0)
  let ρ : P →ₗ[ℂ] ({x // x ∈ D} → ℂ) :=
    { toFun := fun v d => (v : Fin q → ℂ) d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hsupp : (Finset.univ.filter (fun α => (v : Fin q → ℂ) α ≠ 0)).Nonempty := by
      by_contra hem
      apply hne
      ext α
      by_contra hα
      exact hem ⟨α, by simpa using hα⟩
    set δ := (Finset.univ.filter (fun α => (v : Fin q → ℂ) α ≠ 0)).max' hsupp
    have hδ : (v : Fin q → ℂ) δ ≠ 0 := by
      have := Finset.max'_mem _ hsupp
      simpa using this
    have hmax : ∀ α, δ < α → (v : Fin q → ℂ) α = 0 := by
      intro α hα
      by_contra hα'
      have : α ≤ δ := Finset.le_max' _ α (by simpa using hα')
      exact absurd hα (not_lt.2 this)
    have hδD : δ ∈ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, v.2, hδ, hmax⟩
    have := congrFun hv ⟨δ, hδD⟩
    exact hδ this
  have hcard : s ≤ D.card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_coe] at h1
    omega
  let δ : Fin s → Fin q := fun l => (D.equivFin.symm (Fin.castLE hcard l)).1
  have hδinj : Function.Injective δ := by
    intro l l' h
    have := Subtype.ext h
    exact Fin.castLE_injective hcard (D.equivFin.symm.injective this)
  have hδD : ∀ l, δ l ∈ D := fun l => (D.equivFin.symm (Fin.castLE hcard l)).2
  have hex : ∀ l, ∃ v ∈ P, v (δ l) ≠ 0 ∧ ∀ α, δ l < α → v α = 0 := by
    intro l
    have := hδD l
    simpa [D] using this
  choose v hvP hvδ hvmax using hex
  refine ⟨fun l => (v l (δ l))⁻¹ • v l, δ, hδinj, fun l => ⟨P.smul_mem _ (hvP l), ?_, ?_⟩⟩
  · simp [hvδ l]
  · intro α hα; simp [hvmax l α hα]

/-- Coefficients of the block polynomial. -/
lemma coeff_blockPoly (m q i : ℕ) (hq : 0 < q) (hi : i < m) (φ : Fin (m * q) → ℂ) (k : ℕ) :
    (∑ a : Fin (m * q), if a.val / q = i then
        Polynomial.C (φ a) * Polynomial.X ^ (a.val % q) else 0).coeff k =
      if hk : k < q then φ ⟨i * q + k, by nlinarith⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [apply_ite (fun p : Polynomial ℂ => p.coeff k), Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨i * q + k, by nlinarith⟩]
    · have h1 : (i * q + k) / q = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hk, zero_add]
      have h2 : (i * q + k) % q = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      simp [h1, h2]
    · intro a _ ha
      split_ifs with h1 h2
      · exfalso; apply ha; ext
        simp only
        rw [h2, ← h1]; exact (Nat.div_add_mod' a.val q).symm
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h1 h2
    · exfalso; have := Nat.mod_lt a.val hq; omega
    · rfl
    · rfl

end L34Sel

theorem solution (e m : ℕ) (he : 2 ≤ e) (hm : e ^ 2 ≤ m)
    (W : Submodule ℂ (Fin (m * e ^ 2) → ℂ))
    (hW : Module.finrank ℂ W = m * (2 * e - 1)) :
    ∃ i : ℕ, i < m ∧ ∃ φ : Fin (2 * e - 1) → Fin (m * e ^ 2) → ℂ,
      (∀ l, φ l ∈ W) ∧
      (∀ (l : Fin (2 * e - 1)) (a : Fin (m * e ^ 2)), i < a.val / e ^ 2 → φ l a = 0) ∧
      PolynomialData e (fun l => ∑ a : Fin (m * e ^ 2),
        if a.val / e ^ 2 = i then
          Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0) := by
  classical
  have hq0 : 0 < e ^ 2 := by positivity
  have hm0 : 0 < m := lt_of_lt_of_le hq0 hm
  obtain ⟨i, hi, hgap⟩ := L34Sel.pigeonhole m (e ^ 2) (2 * e - 1) hq0 hm0 (by omega) W hW
  let V := (W ⊓ L34Sel.G (m * e ^ 2) (e ^ 2) (i + 1) : Submodule ℂ _)
  let U := (W ⊓ L34Sel.G (m * e ^ 2) (e ^ 2) i : Submodule ℂ _)
  let π : (Fin (m * e ^ 2) → ℂ) →ₗ[ℂ] (Fin (e ^ 2) → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun α : Fin (e ^ 2) =>
      (⟨i * e ^ 2 + α.val, by nlinarith [α.2]⟩ : Fin (m * e ^ 2)))
  have hπ : ∀ (ψ : Fin (m * e ^ 2) → ℂ) (α : Fin (e ^ 2)),
      π ψ α = ψ ⟨i * e ^ 2 + α.val, by nlinarith [α.2]⟩ := fun _ _ => rfl
  have hdim : 2 * e - 1 ≤ Module.finrank ℂ (V.map π) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V)
    rw [LinearMap.range_domRestrict] at hrn
    have hker : Module.finrank ℂ (LinearMap.ker (π.domRestrict V)) ≤ Module.finrank ℂ U := by
      let g : LinearMap.ker (π.domRestrict V) →ₗ[ℂ] U :=
        { toFun := fun x => ⟨x.1.1, by
            refine Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 x.1.2).1, ?_⟩
            intro a ha
            rcases Nat.lt_or_ge i (a.val / e ^ 2) with h | h
            · exact (Submodule.mem_inf.1 x.1.2).2 a (by omega)
            · have hai : a.val / e ^ 2 = i := by omega
              have h0 := congrFun (LinearMap.mem_ker.1 x.2)
                ⟨a.val % e ^ 2, Nat.mod_lt _ hq0⟩
              simp only [LinearMap.domRestrict_apply, hπ, Pi.zero_apply] at h0
              have : (⟨i * e ^ 2 + a.val % e ^ 2, by nlinarith [Nat.mod_lt a.val hq0]⟩ :
                  Fin (m * e ^ 2)) = a := by
                ext; simp only; rw [← hai, mul_comm]; exact Nat.div_add_mod a.val (e ^ 2)
              rw [this] at h0; exact h0⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      apply LinearMap.finrank_le_finrank_of_injective (f := g)
      intro x y h
      have h' : x.1.1 = y.1.1 := congrArg (fun z : U => (z : Fin (m * e ^ 2) → ℂ)) h
      exact Subtype.ext (Subtype.ext h')
    have : Module.finrank ℂ V = Module.finrank ℂ (V.map π) +
        Module.finrank ℂ (LinearMap.ker (π.domRestrict V)) := hrn.symm
    have hgap' : Module.finrank ℂ U + (2 * e - 1) ≤ Module.finrank ℂ V := hgap
    omega
  obtain ⟨w, δ, hδ, hw⟩ := L34Sel.pivots (e ^ 2) (2 * e - 1) (V.map π) hdim
  have hlift : ∀ l, ∃ ψ ∈ V, π ψ = w l := fun l => (Submodule.mem_map.1 (hw l).1)
  choose φ hφV hφw using hlift
  have hcoeff : ∀ l k, (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
        Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).coeff k =
      if hk : k < e ^ 2 then w l ⟨k, hk⟩ else 0 := by
    intro l k
    rw [L34Sel.coeff_blockPoly m (e ^ 2) i hq0 hi (φ l) k]
    split_ifs with hk
    · rw [← hφw l, hπ]
    · rfl
  have hdeg : ∀ l, (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
        Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).natDegree = (δ l).val ∧
      (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
        Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).Monic := by
    intro l
    have hc1 : (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
        Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).coeff (δ l).val = 1 := by
      rw [hcoeff, dif_pos (δ l).2]; exact (hw l).2.1
    have hle : (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
        Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).natDegree ≤ (δ l).val := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff]
      split_ifs with hk'
      · exact (hw l).2.2 ⟨k, hk'⟩ hk
      · rfl
    have hge : (δ l).val ≤ (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
        Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact one_ne_zero)
    have heq := le_antisymm hle hge
    refine ⟨heq, ?_⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, heq, hc1]
  refine ⟨i, hi, φ, fun l => (Submodule.mem_inf.1 (hφV l)).1,
    fun l a ha => (Submodule.mem_inf.1 (hφV l)).2 a (by omega), ?_, ?_, ?_⟩
  · intro l; exact (hdeg l).2
  · intro l l' h
    simp only at h
    rw [(hdeg l).1, (hdeg l').1] at h
    exact hδ (Fin.ext h)
  · intro l; rw [(hdeg l).1]; exact (δ l).2
