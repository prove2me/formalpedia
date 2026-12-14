-- Prove2me | solution 1 for ChainMapGadgets.eq_42
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:37:53.314196+00:00
-- url     : https://prove2.me/submissions/a746fe24-6cf9-4742-b94a-38bdbc81bf2a

import Mathlib
import Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_efd9fff7

/-- Uniqueness of the logical coefficient matrix: if the rows of `L` are independent modulo
`range M`, then `M β + Lᵀ G = M β' + Lᵀ G'` forces `G = G'`. -/
lemma uniq_decomp {K : Type*} [Field K] {n r k m : ℕ} (M : Matrix (Fin n) (Fin r) K)
    (L : Matrix (Fin k) (Fin n) K)
    (hind : ∀ c : Fin k → K, (∑ i, c i • L i) ∈ LinearMap.range (mulVecLin M) → c = 0)
    (β β' : Matrix (Fin r) (Fin m) K) (G G' : Matrix (Fin k) (Fin m) K)
    (h : M * β + Lᵀ * G = M * β' + Lᵀ * G') : G = G' := by
  have h2 : Lᵀ * (G - G') = M * (β' - β) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (Lᵀ * G)]
    exact h
  ext i j
  have hc := hind (fun i => (G - G') i j) ⟨fun s => (β' - β) s j, ?_⟩
  · have := congrFun hc i
    simpa [sub_eq_zero] using this
  · ext a
    have := congrFun (congrFun h2 a) j
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- Existence of a decomposition `X = M β + Lᵀ G` when every column of `X` lies in
`range M ⊔ span (rows of L)`. -/
lemma exists_decomp {K : Type*} [Field K] {n r k m : ℕ} (M : Matrix (Fin n) (Fin r) K)
    (L : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin m) K)
    (h : ∀ j, (fun a => X a j) ∈
      LinearMap.range (mulVecLin M) ⊔ Submodule.span K (Set.range fun i => L i)) :
    ∃ (G : Matrix (Fin k) (Fin m) K) (β : Matrix (Fin r) (Fin m) K), X = M * β + Lᵀ * G := by
  have h' : ∀ j, ∃ (w : Fin r → K) (c : Fin k → K),
      (fun a => X a j) = M *ᵥ w + ∑ i, c i • L i := by
    intro j
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (h j)
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz
    exact ⟨w, c, hyz.symm⟩
  choose w c hwc using h'
  refine ⟨Matrix.of fun i j => c j i, Matrix.of fun s j => w j s, ?_⟩
  ext a j
  have := congrFun (hwc j) a
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at this
  rw [this]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Chain-map components of an element of `Hom₁`. -/
lemma hom1_chain (B A : CSSCode) (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (hγ : γ ∈ Hom1 B A) :
    ∃ (γ2 : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2)) (γ0 : Matrix (Fin A.rX) (Fin B.rX) (ZMod 2)),
      A.HZᵀ * γ2 = γ * B.HZᵀ ∧ A.HX * γ = γ0 * B.HX := by
  obtain ⟨⟨γ2, γ1', γ0⟩, ⟨h1, h2⟩, hproj⟩ := hγ
  change γ1' = γ at hproj
  subst hproj
  exact ⟨γ2, γ0, h1, h2⟩

lemma hom1_cycles (B A : CSSCode) (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (hγ : γ ∈ Hom1 B A) (v : Fin B.n → ZMod 2) (hv : v ∈ B.cycles) : γ *ᵥ v ∈ A.cycles := by
  obtain ⟨γ2, γ0, _, h2⟩ := hom1_chain B A γ hγ
  simp only [CSSCode.cycles, LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  rw [mulVec_mulVec, h2, ← mulVec_mulVec, hv, mulVec_zero]

lemma hom1_cocycles (B A : CSSCode) (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (hγ : γ ∈ Hom1 B A) (x : Fin A.n → ZMod 2) (hx : x ∈ A.cocycles) :
    γᵀ *ᵥ x ∈ B.cocycles := by
  obtain ⟨γ2, γ0, h1, _⟩ := hom1_chain B A γ hγ
  have h1' : B.HZ * γᵀ = γ2ᵀ * A.HZ := by
    have := congrArg Matrix.transpose h1
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose] at this
    exact this.symm
  simp only [CSSCode.cocycles, LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  rw [mulVec_mulVec, h1', ← mulVec_mulVec, hx, mulVec_zero]

lemma existsZ (B A : CSSCode) {kA kB : ℕ}
    (LZA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLZB : IsZLogicalBasis B LZB)
    (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ : γ ∈ Hom1 B A) :
    ∃ (G : Matrix (Fin kA) (Fin kB) (ZMod 2)) (β : Matrix (Fin A.rZ) (Fin kB) (ZMod 2)),
      γ * LZBᵀ = A.HZᵀ * β + LZAᵀ * G := by
  apply exists_decomp
  intro j
  have hcol : (fun a => (γ * LZBᵀ) a j) = γ *ᵥ LZB j := by
    ext a
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  have hmem := hom1_cycles B A γ hγ (LZB j) (hLZB.1 j)
  rw [← hLZA.2.1] at hmem
  exact hmem

lemma existsX (B A : CSSCode) {kA kB : ℕ}
    (LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLXA : IsXLogicalBasis A LXA) (hLXB : IsXLogicalBasis B LXB)
    (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ : γ ∈ Hom1 B A) :
    ∃ (G : Matrix (Fin kB) (Fin kA) (ZMod 2)) (β : Matrix (Fin B.rX) (Fin kA) (ZMod 2)),
      γᵀ * LXAᵀ = B.HXᵀ * β + LXBᵀ * G := by
  apply exists_decomp
  intro j
  have hcol : (fun a => (γᵀ * LXAᵀ) a j) = γᵀ *ᵥ LXA j := by
    ext a
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  have hmem := hom1_cocycles B A γ hγ (LXA j) (hLXA.1 j)
  rw [← hLXB.2.1] at hmem
  exact hmem

lemma gammaZ_eq (B A : CSSCode) {kA kB : ℕ}
    (LZA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (G : Matrix (Fin kA) (Fin kB) (ZMod 2)) (β : Matrix (Fin A.rZ) (Fin kB) (ZMod 2))
    (h : γ * LZBᵀ = A.HZᵀ * β + LZAᵀ * G) : GammaZ B A LZA LZB γ = G := by
  have hex : ∃ (G : Matrix (Fin kA) (Fin kB) (ZMod 2)) (β : Matrix (Fin A.rZ) (Fin kB) (ZMod 2)),
      γ * LZBᵀ = A.HZᵀ * β + LZAᵀ * G := ⟨G, β, h⟩
  unfold GammaZ
  rw [dif_pos hex]
  obtain ⟨β', hβ'⟩ := hex.choose_spec
  exact uniq_decomp A.HZᵀ LZA hLZA.2.2 β' β _ G (hβ'.symm.trans h)

lemma gammaX_eq (B A : CSSCode) {kA kB : ℕ}
    (LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLXB : IsXLogicalBasis B LXB) (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (G : Matrix (Fin kB) (Fin kA) (ZMod 2)) (β : Matrix (Fin B.rX) (Fin kA) (ZMod 2))
    (h : γᵀ * LXAᵀ = B.HXᵀ * β + LXBᵀ * G) : GammaX B A LXA LXB γ = G := by
  have hex : ∃ (G : Matrix (Fin kB) (Fin kA) (ZMod 2)) (β : Matrix (Fin B.rX) (Fin kA) (ZMod 2)),
      γᵀ * LXAᵀ = B.HXᵀ * β + LXBᵀ * G := ⟨G, β, h⟩
  unfold GammaX
  rw [dif_pos hex]
  obtain ⟨β', hβ'⟩ := hex.choose_spec
  exact uniq_decomp B.HXᵀ LXB hLXB.2.2 β' β _ G (hβ'.symm.trans h)

lemma la_add (A B : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLXA : IsXLogicalBasis A LXA)
    (hLZB : IsZLogicalBasis B LZB) (hLXB : IsXLogicalBasis B LXB)
    (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ : γ ∈ Hom1 B A)
    (γ' : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ' : γ' ∈ Hom1 B A) :
    logicalAction B A LZA LXA LZB LXB (γ + γ') =
      logicalAction B A LZA LXA LZB LXB γ + logicalAction B A LZA LXA LZB LXB γ' := by
  obtain ⟨G, β, h⟩ := existsZ B A LZA LZB hLZA hLZB γ hγ
  obtain ⟨G', β', h'⟩ := existsZ B A LZA LZB hLZA hLZB γ' hγ'
  obtain ⟨H, δ, k⟩ := existsX B A LXA LXB hLXA hLXB γ hγ
  obtain ⟨H', δ', k'⟩ := existsX B A LXA LXB hLXA hLXB γ' hγ'
  unfold logicalAction
  rw [gammaZ_eq B A LZA LZB hLZA γ G β h, gammaZ_eq B A LZA LZB hLZA γ' G' β' h',
    gammaX_eq B A LXA LXB hLXB γ H δ k, gammaX_eq B A LXA LXB hLXB γ' H' δ' k']
  rw [gammaZ_eq B A LZA LZB hLZA (γ + γ') (G + G') (β + β') (by
      rw [Matrix.add_mul, h, h', Matrix.mul_add, Matrix.mul_add]; abel),
    gammaX_eq B A LXA LXB hLXB (γ + γ') (H + H') (δ + δ') (by
      rw [transpose_add, Matrix.add_mul, k, k', Matrix.mul_add, Matrix.mul_add]; abel)]
  rfl

lemma la_smul (A B : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLXA : IsXLogicalBasis A LXA)
    (hLZB : IsZLogicalBasis B LZB) (hLXB : IsXLogicalBasis B LXB)
    (c : ZMod 2) (γ : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ : γ ∈ Hom1 B A) :
    logicalAction B A LZA LXA LZB LXB (c • γ) = c • logicalAction B A LZA LXA LZB LXB γ := by
  obtain ⟨G, β, h⟩ := existsZ B A LZA LZB hLZA hLZB γ hγ
  obtain ⟨H, δ, k⟩ := existsX B A LXA LXB hLXA hLXB γ hγ
  unfold logicalAction
  rw [gammaZ_eq B A LZA LZB hLZA γ G β h, gammaX_eq B A LXA LXB hLXB γ H δ k]
  rw [gammaZ_eq B A LZA LZB hLZA (c • γ) (c • G) (c • β) (by
      rw [Matrix.smul_mul, h, Matrix.mul_smul, Matrix.mul_smul, smul_add]),
    gammaX_eq B A LXA LXB hLXB (c • γ) (c • H) (c • δ) (by
      rw [transpose_smul, Matrix.smul_mul, k, Matrix.mul_smul, Matrix.mul_smul, smul_add])]
  rfl

end P2M_efd9fff7

theorem solution (A B : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLXA : IsXLogicalBasis A LXA)
    (hLZB : IsZLogicalBasis B LZB) (hLXB : IsXLogicalBasis B LXB) :
    (∀ γ ∈ Hom1 B A, ∀ γ' ∈ Hom1 B A,
        logicalAction B A LZA LXA LZB LXB (γ + γ') =
          logicalAction B A LZA LXA LZB LXB γ + logicalAction B A LZA LXA LZB LXB γ') ∧
      (∀ (c : ZMod 2), ∀ γ ∈ Hom1 B A,
        logicalAction B A LZA LXA LZB LXB (c • γ) = c • logicalAction B A LZA LXA LZB LXB γ) ∧
      ∀ {t : ℕ}
        (T : (Matrix (Fin kA) (Fin kB) (ZMod 2) × Matrix (Fin kB) (Fin kA) (ZMod 2)) →ₗ[ZMod 2]
          (Fin t → ZMod 2))
        (b : Fin t → ZMod 2),
        targetedFamily B A LZA LXA LZB LXB T b = ∅ ∨
          ∀ γ0 ∈ targetedFamily B A LZA LXA LZB LXB T b,
            targetedFamily B A LZA LXA LZB LXB T b =
              (fun δ => γ0 + δ) ''
                {δ | δ ∈ Hom1 B A ∧ T (logicalAction B A LZA LXA LZB LXB δ) = 0} := by
  have hadd := P2M_efd9fff7.la_add A B LZA LXA LZB LXB hLZA hLXA hLZB hLXB
  refine ⟨fun γ hγ γ' hγ' => hadd γ hγ γ' hγ',
    fun c γ hγ => P2M_efd9fff7.la_smul A B LZA LXA LZB LXB hLZA hLXA hLZB hLXB c γ hγ, ?_⟩
  intro t T b
  right
  rintro γ0 ⟨hγ0, hb⟩
  ext γ
  constructor
  · rintro ⟨hγ, hγb⟩
    have hsub : γ - γ0 ∈ Hom1 B A := Submodule.sub_mem _ hγ hγ0
    refine ⟨γ - γ0, ⟨hsub, ?_⟩, ?_⟩
    · have h1 : logicalAction B A LZA LXA LZB LXB γ =
          logicalAction B A LZA LXA LZB LXB γ0 + logicalAction B A LZA LXA LZB LXB (γ - γ0) := by
        rw [← hadd γ0 hγ0 (γ - γ0) hsub, add_sub_cancel]
      rw [h1, map_add, hb] at hγb
      have h2 : T (logicalAction B A LZA LXA LZB LXB (γ - γ0)) = b - b := by
        rw [eq_sub_iff_add_eq, add_comm, hγb]
      rw [h2, sub_self]
    · simp only
      abel
  · rintro ⟨δ, ⟨hδ, hδ0⟩, rfl⟩
    refine ⟨Submodule.add_mem _ hγ0 hδ, ?_⟩
    rw [hadd γ0 hγ0 δ hδ, map_add, hb, hδ0, add_zero]
