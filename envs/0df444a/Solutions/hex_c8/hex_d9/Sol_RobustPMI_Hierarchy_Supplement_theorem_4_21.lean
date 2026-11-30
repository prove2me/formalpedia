-- Prove2me | solution 1 for RobustPMI.Hierarchy.Supplement.theorem_4_21
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:43:05.79743+00:00
-- url     : https://prove2.me/submissions/a675f112-3986-4426-8866-435b012536bc

import Mathlib
import Definitions.hex_e8.hex_14.Def_RobustPMI_Hierarchy_Model
import Definitions.hex_55.hex_66.Def_RobustPMI_Hierarchy_Supplement_Model

open RobustPMI
open RobustPMI.Hierarchy
open RobustPMI.Hierarchy.Supplement

open MvPolynomial Matrix Filter Topology
set_option maxHeartbeats 0

/-- Theorem 4.21 (p. 28): let `k ≥ max{⌈deg F/2⌉, ⌈deg G/2⌉}`, let `S⋆_k` be an optimal solution of
(4.18), and let the FEC (4.8) (with `k_x = max{deg F, deg G}`) hold at the order `t`, with
`d_G ≥ 1`. Then (i) the truncation `(S⋆_{k,α})_{|α| ≤ 2t}` admits a representing measure
`∑_i W_i δ_{x^{(i)}}`, `x^{(i)} ∈ 𝒳`, `W_i ⪰ 0`, with `∑_i tr(W_i) = 1`; (ii) `λ_k^primal = λ⋆`
(and this common value is `𝓛_{S⋆_k}(F)`); (iii) for every such measure and every decomposition
`W_i = ∑_l v^{(i,l)} (v^{(i,l)})ᵀ`, `F(x^{(i)}) v^{(i,l)} = λ⋆ v^{(i,l)}`. -/
theorem solution {n m q : ℕ} (F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
    (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ))
    (hF : F.IsSymm) (hG : G.IsSymm)
    (k : ℕ) (hk : max ((degMat F + 1) / 2) ((degMat G + 1) / 2) ≤ k)
    (S : MatSeq (Fin n) (Fin m)) (hS : IsLamPrimalOpt F G k S)
    (hdG : 1 ≤ dG G) (t : ℕ) (hFEC : FECAt (max (degMat F) (degMat G)) G k t S) :
    (∃ μ : AtomicMeasure m G, Represents μ t S ∧ ∑ i, (μ.W i).trace = 1) ∧
    (lamprimal F G k = lamstar F G ∧ lamstar F G = (riesz S F : EReal)) ∧
    (∀ μ : AtomicMeasure m G, Represents μ t S →
      ∀ (i : Fin μ.r) (mi : ℕ) (v : Fin mi → Fin m → ℝ), IsRankOneDecomp (μ.W i) v →
        ∀ l, F.map (eval (μ.pts i)) *ᵥ v l = riesz S F • v l) := by
          have flat : ∀ {n m q : ℕ} (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (hG : G.IsSymm) (k t : ℕ) (S : MatSeq (Fin n) (Fin m)) (hS : S ∈ MM k G) (hdG : 1 ≤ dG G) (hdt : dG G ≤ t) (htk : t ≤ k) (hrank : (momentMat t S).rank = (momentMat (t - dG G) S).rank), ∃ μ : AtomicMeasure m G, Represents μ t S := by
            intro n m q G hG k t S hS hdG hdt htk hrank
            classical
            obtain ⟨hSsymm, hSM, hSL⟩ := hS
            have hmono : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α ∈ monos (σ := Fin n) d ↔ α.degree ≤ d := by
              intro d α
              simp only [monos, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
              intro h i
              exact (Finsupp.le_degree i α).trans h
            have hMt : (momentMat t S).PosSemidef := by
              have := hSM.submatrix (fun p : (monos (σ := Fin n) t) × Fin m =>
                ((⟨p.1.1, (hmono _ _).2 (((hmono _ _).1 p.1.2).trans htk)⟩, p.2) : (monos (σ := Fin n) k) × Fin m))
              exact this
            have hLt : (locMat (t - dG G) G S).PosSemidef := by
              have := hSL.submatrix (fun p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) =>
                ((⟨p.1.1, (hmono _ _).2 (((hmono _ _).1 p.1.2).trans (by omega))⟩, p.2) : (monos (σ := Fin n) (k - dG G)) × (Fin m × Fin q)))
              exact this
            have h1 : ∃ (v : (monos (σ := Fin n) t) × Fin m → EuclideanSpace ℝ ((monos (σ := Fin n) t) × Fin m)),
                (∀ p p', inner ℝ (v p) (v p') = S (p.1.1 + p'.1.1) p.2 p'.2) ∧
                ∀ p, ∃ c : (monos (σ := Fin n) (t - dG G)) × Fin m → ℝ,
                  v p = ∑ r, c r • v (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2) := by
              obtain ⟨B, hB⟩ : ∃ B : Matrix ((monos (σ := Fin n) t) × Fin m) ((monos (σ := Fin n) t) × Fin m) ℝ,
                  momentMat t S = Bᴴ * B := by
                open scoped MatrixOrder in
                exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hMt)
              set e : (monos (σ := Fin n) (t - dG G)) × Fin m → (monos (σ := Fin n) t) × Fin m :=
                fun r => (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2) with he
              have hB' : momentMat (t - dG G) S = (B.submatrix id e)ᴴ * (B.submatrix id e) := by
                have : momentMat (t - dG G) S = (momentMat t S).submatrix e e := rfl
                rw [this, hB]
                ext i j
                simp [Matrix.mul_apply]
              have hr : B.rank = (B.submatrix id e).rank := by
                rw [← Matrix.rank_conjTranspose_mul_self B, ← hB, hrank, hB', Matrix.rank_conjTranspose_mul_self]
              rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at hr
              have hle : Submodule.span ℝ (Set.range (B.submatrix id e).col) ≤ Submodule.span ℝ (Set.range B.col) := by
                apply Submodule.span_mono
                rintro _ ⟨r, rfl⟩
                exact ⟨e r, rfl⟩
              have heq := Submodule.eq_of_le_of_finrank_eq hle hr.symm
              refine ⟨fun p => WithLp.toLp 2 (B.col p), ?_, ?_⟩
              · intro p p'
                have : momentMat t S p p' = S (p.1.1 + p'.1.1) p.2 p'.2 := rfl
                rw [← this, hB]
                simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]
              · intro p
                have hp : B.col p ∈ Submodule.span ℝ (Set.range (B.submatrix id e).col) := by
                  rw [heq]; exact Submodule.subset_span ⟨p, rfl⟩
                rw [Submodule.mem_span_range_iff_exists_fun] at hp
                obtain ⟨c, hc⟩ := hp
                refine ⟨c, ?_⟩
                ext i
                have := congrFun hc i
                simp only [Finset.sum_apply, Pi.smul_apply] at this
                simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
                rw [← this]; rfl
            have h2 : ∃ (d : ℕ) (b : (Fin n →₀ ℕ) → Fin m → EuclideanSpace ℝ (Fin d)),
                (∀ α β j j', α.degree ≤ t → β.degree ≤ t → inner ℝ (b α j) (b β j') = S (α + β) j j') ∧
                ∀ u, ∃ c : (monos (σ := Fin n) (t - dG G)) × Fin m → ℝ, u = ∑ r, c r • b r.1.1 r.2 := by
              obtain ⟨v, hv, hgen⟩ := h1
              set V := Submodule.span ℝ (Set.range v) with hV
              let φ := (stdOrthonormalBasis ℝ V).repr
              have hmem : ∀ p, v p ∈ V := fun p => Submodule.subset_span ⟨p, rfl⟩
              obtain ⟨bb, hbb⟩ : ∃ bb : (Fin n →₀ ℕ) → Fin m → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
                  ∀ α j (h : α.degree ≤ t), bb α j = φ ⟨v (⟨α, (hmono _ _).2 h⟩, j), hmem _⟩ :=
                ⟨fun α j => if h : α.degree ≤ t then φ ⟨v (⟨α, (hmono _ _).2 h⟩, j), hmem _⟩ else 0,
                  fun α j h => by simp only [dif_pos h]⟩
              refine ⟨Module.finrank ℝ V, bb, ?_, ?_⟩
              · intro α β j j' hα hβ
                rw [hbb _ _ hα, hbb _ _ hβ, LinearIsometryEquiv.inner_map_map]
                exact hv _ _
              · intro u
                have key : ∀ x ∈ V, ∃ c : (monos (σ := Fin n) (t - dG G)) × Fin m → ℝ, 
                    x = ∑ r, c r • v (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2) := by
                  intro x hx
                  have hsub : V ≤ Submodule.span ℝ (Set.range (fun r : (monos (σ := Fin n) (t - dG G)) × Fin m => v (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2))) := by
                    rw [hV, Submodule.span_le]
                    rintro _ ⟨p, rfl⟩
                    obtain ⟨c, hc⟩ := hgen p
                    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, hc.symm⟩
                  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hsub hx)
                  exact ⟨c, hc.symm⟩
                obtain ⟨c, hc⟩ := key (φ.symm u) (φ.symm u).2
                refine ⟨c, ?_⟩
                apply φ.symm.injective
                apply Subtype.ext
                rw [hc, map_sum, Submodule.coe_sum]
                apply Finset.sum_congr rfl
                intro r _
                rw [hbb _ _ (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _)), map_smul, LinearIsometryEquiv.symm_apply_apply]
                rfl
            obtain ⟨d, b, hb, hgen⟩ := h2
            have hsep : ∀ u, (∀ α j, α.degree ≤ t - dG G → inner ℝ u (b α j) = (0:ℝ)) → u = 0 := by
              intro u hu
              obtain ⟨c, hc⟩ := hgen u
              have : inner ℝ u u = (0:ℝ) := by
                conv_lhs => rw [hc]
                rw [← hc, hc, inner_sum, ← hc]
                apply Finset.sum_eq_zero
                intro r _
                rw [inner_smul_right, hu _ _ ((hmono _ _).1 r.1.2), mul_zero]
              exact inner_self_eq_zero.1 this
            have hop : ∃ X : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
                ∀ i u β j, β.degree + 1 ≤ t →
                  inner ℝ (X i u) (b β j) = (inner ℝ u (b (β + Finsupp.single i 1) j) : ℝ) := by
              set T := Fintype.linearCombination ℝ
                (fun r : (monos (σ := Fin n) (t - dG G)) × Fin m => b r.1.1 r.2) with hT
              have hTs : LinearMap.range T = ⊤ := by
                rw [LinearMap.range_eq_top]
                intro u
                obtain ⟨c, hc⟩ := hgen u
                exact ⟨c, by rw [hc, hT, Fintype.linearCombination_apply]⟩
              obtain ⟨g, hg⟩ := T.exists_rightInverse_of_surjective hTs
              refine ⟨fun i => (Fintype.linearCombination ℝ
                (fun r : (monos (σ := Fin n) (t - dG G)) × Fin m => b (r.1.1 + Finsupp.single i 1) r.2)) ∘ₗ g, ?_⟩
              intro i u β j hβ
              have hu : u = T (g u) := by
                have := LinearMap.congr_fun hg u
                simpa using this.symm
              conv_rhs => rw [hu]
              rw [hT, LinearMap.comp_apply, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
                sum_inner, sum_inner]
              apply Finset.sum_congr rfl
              intro r _
              have hr := (hmono _ _).1 r.1.2
              rw [inner_smul_left, inner_smul_left, hb, hb]
              · congr 2; abel
              · omega
              · simp only [map_add, Finsupp.degree_single]; omega
              · simp only [map_add, Finsupp.degree_single]; omega
              · omega
            obtain ⟨X, hX⟩ := hop
            have hXb : ∀ i α j, α.degree + 1 ≤ t → X i (b α j) = b (α + Finsupp.single i 1) j := by
              intro i α j hα
              rw [← sub_eq_zero]
              apply hsep
              intro β j' hβ
              rw [inner_sub_left, hX _ _ _ _ (by omega), hb, hb, sub_eq_zero]
              · exact congrArg (fun γ => S γ j j') (by abel)
              · simp only [map_add, Finsupp.degree_single]; omega
              · omega
              · omega
              · simp only [map_add, Finsupp.degree_single]; omega
            have hXsymm : ∀ i, (X i).IsSymmetric := by
              intro i u w
              obtain ⟨c, hc⟩ := hgen w
              rw [hc, map_sum, inner_sum, inner_sum]
              apply Finset.sum_congr rfl
              intro r _
              have hr := (hmono _ _).1 r.1.2
              rw [map_smul, inner_smul_right, inner_smul_right, hX _ _ _ _ (by omega), hXb _ _ _ (by omega)]
            have hXcomm : Pairwise (Function.onFun Commute X) := by
              intro i j hij
              show X i * X j = X j * X i
              apply LinearMap.ext
              intro u
              have key : ∀ α j', α.degree ≤ t - dG G → X i (X j (b α j')) = X j (X i (b α j')) := by
                intro α j' hα
                rw [← sub_eq_zero]
                apply hsep
                intro β j'' hβ
                rw [hXb j α j' (by omega), hXb i α j' (by omega), inner_sub_left, hX _ _ _ _ (by omega), hX _ _ _ _ (by omega), hb, hb, sub_eq_zero]
                · exact congrArg (fun γ => S γ j' j'') (by abel)
                all_goals (simp only [map_add, Finsupp.degree_single]; omega)
              obtain ⟨c, hc⟩ := hgen u
              simp only [Module.End.mul_apply]
              rw [hc]
              simp only [map_sum, map_smul]
              apply Finset.sum_congr rfl
              intro r _
              rw [key _ _ ((hmono _ _).1 r.1.2)]
            have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hXsymm hXcomm
            have horth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hXsymm
            have hf : ∀ j, ∃ f : (Fin n → ℝ) →₀ EuclideanSpace ℝ (Fin d),
                (∀ a i, X i (f a) = a i • f a) ∧ (f.sum fun _ x => x) = b 0 j := by
              intro j
              have : b 0 j ∈ ⨆ χ : Fin n → ℝ, ⨅ i, Module.End.eigenspace (X i) (χ i) := by rw [htop]; trivial
              obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 this
              refine ⟨f, fun a i => ?_, hs⟩
              exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (hf a) i)
            choose w hwX hwsum using hf
            have hworth : ∀ (a a' : Fin n → ℝ) (u u' : EuclideanSpace ℝ (Fin d)), a ≠ a' → (∀ i, X i u = a i • u) → (∀ i, X i u' = a' i • u') →
                inner ℝ u u' = (0:ℝ) := by
              intro a a' u u' haa h h'
              have := horth haa ⟨u, (Submodule.mem_iInf _).2 fun i => Module.End.mem_eigenspace_iff.2 (h i)⟩
                ⟨u', (Submodule.mem_iInf _).2 fun i => Module.End.mem_eigenspace_iff.2 (h' i)⟩
              simpa using this
            obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n → ℝ), A = Finset.univ.biUnion fun j => (w j).support := ⟨_, rfl⟩
            have hw0 : ∀ j, b 0 j = ∑ a ∈ A, w j a := by
              intro j
              rw [← hwsum j, Finsupp.sum]
              apply Finset.sum_subset
              · rw [hA]; exact Finset.subset_biUnion_of_mem (fun j => (w j).support) (Finset.mem_univ j)
              · intro a _ ha; simpa using ha
            have hwb : ∀ α j, α.degree ≤ t → b α j = ∑ a ∈ A, (eval a (monomial α (1:ℝ))) • w j a := by
              have key : ∀ (e : ℕ) (α : Fin n →₀ ℕ) (j : Fin m), α.degree = e → α.degree ≤ t →
                  b α j = ∑ a ∈ A, (eval a (monomial α (1:ℝ))) • w j a := by
                intro e
                induction e with
                | zero =>
                  intro α j h0 _
                  have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 h0
                  subst this
                  rw [hw0]
                  apply Finset.sum_congr rfl
                  intro a _
                  simp
                | succ e ih =>
                  intro α j h0 ht
                  have hne : α ≠ 0 := by
                    rintro rfl
                    simp at h0
                  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
                  have hle : Finsupp.single i 1 ≤ α := by
                    rw [Finsupp.single_le_iff]
                    exact Nat.one_le_iff_ne_zero.2 hi
                  obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i 1 := ⟨α - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
                  have hd : β.degree = e := by
                    simp only [map_add, Finsupp.degree_single] at h0; omega
                  have hd' : β.degree + 1 ≤ t := by
                    simp only [map_add, Finsupp.degree_single] at ht; omega
                  rw [← hXb i β j hd', ih β j hd (by omega), map_sum]
                  apply Finset.sum_congr rfl
                  intro a _
                  rw [map_smul, hwX, smul_smul]
                  congr 1
                  have : eval a (monomial (β + Finsupp.single i 1) (1:ℝ)) = eval a (monomial β (1:ℝ)) * eval a (monomial (Finsupp.single i 1) (1:ℝ)) := by
                    rw [← map_mul, monomial_mul, one_mul]
                  rw [this]
                  congr 1
                  rw [← X_pow_eq_monomial]; simp
              exact fun α j h => key _ α j rfl h
            have hSf : ∀ α j j', α.degree ≤ 2 * t → S α j j' = ∑ a ∈ A, eval a (monomial α (1:ℝ)) * inner ℝ (w j a) (w j' a) := by
              intro γ j j' hγ
              obtain ⟨α, β, hαβ, hα, hβ⟩ : ∃ α β : Fin n →₀ ℕ, α + β = γ ∧ α.degree ≤ t ∧ β.degree ≤ t := by
                obtain ⟨α, hα, hd⟩ := Finsupp.exists_le_degree_eq γ (min t γ.degree) (min_le_right _ _)
                refine ⟨α, γ - α, add_tsub_cancel_of_le hα, by omega, ?_⟩
                have h : α + (γ - α) = γ := add_tsub_cancel_of_le hα
                have h' := congrArg Finsupp.degree h
                rw [map_add] at h'
                omega
              rw [← hαβ, ← hb α β j j' hα hβ, hwb _ _ hα, hwb _ _ hβ, sum_inner]
              apply Finset.sum_congr rfl
              intro a ha
              rw [inner_sum, Finset.sum_eq_single a]
              · have : eval a (monomial (α + β) (1:ℝ)) = eval a (monomial α (1:ℝ)) * eval a (monomial β (1:ℝ)) := by
                  rw [← map_mul, monomial_mul, one_mul]
                rw [inner_smul_left, inner_smul_right, this]
                simp only [RCLike.conj_to_real]; ring
              · intro a' _ hne
                rw [inner_smul_left, inner_smul_right, hworth a a' _ _ hne.symm (hwX j a) (hwX j' a')]
                simp
              · exact fun h => absurd ha h
            have hmemX : ∀ a ∈ A, ∀ j, w j a ≠ 0 → a ∈ Xset G := by
              intro a ha j0 hwne
              have hmonmul : ∀ (a : Fin n → ℝ) (α β : Fin n →₀ ℕ), eval a (monomial (α + β) (1:ℝ)) = eval a (monomial α (1:ℝ)) * eval a (monomial β (1:ℝ)) := by
                intro a α β
                rw [← map_mul, monomial_mul, one_mul]
              refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
              · ext i j
                simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
                rw [hG.apply]
              intro z
              obtain ⟨c, hc⟩ := hgen (w j0 a)
              obtain ⟨ω, hω⟩ : ∃ ω : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d), ∀ a', ω a' =
                  ∑ r, (c r * eval a' (monomial r.1.1 (1:ℝ))) • w r.2 a' := ⟨_, fun _ => rfl⟩
              have hsum : ∑ a' ∈ A, ω a' = w j0 a := by
                rw [hc]
                simp only [hω]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro r _
                rw [hwb _ _ (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _)), Finset.smul_sum]
                apply Finset.sum_congr rfl
                intro a' _
                rw [smul_smul]
              have hωX : ∀ a' i, X i (ω a') = a' i • ω a' := by
                intro a' i
                rw [hω, map_sum, Finset.smul_sum]
                apply Finset.sum_congr rfl
                intro r _
                rw [map_smul, hwX, smul_comm]
              have hself : ∀ a' ∈ A, inner ℝ (ω a') (ω a') = (inner ℝ (ω a') (w j0 a) : ℝ) := by
                intro a' ha'
                rw [← hsum, inner_sum, Finset.sum_eq_single a']
                · intro a'' _ hne
                  exact hworth _ _ _ _ hne.symm (hωX _) (hωX _)
                · exact fun h => absurd ha' h
              have hzero : ∀ a' ∈ A, a' ≠ a → ω a' = 0 := by
                intro a' ha' hne
                have := hself a' ha'
                rw [hworth _ _ _ _ hne (hωX _) (hwX j0 a)] at this
                exact inner_self_eq_zero.1 this
              have hωa : ω a = w j0 a := by
                rw [← hsum, Finset.sum_eq_single a]
                · intro a' ha' hne; exact hzero a' ha' hne
                · exact fun h => absurd ha h
              have hdeg : ∀ γ ∈ suppMat G, γ.degree ≤ 2 * dG G := by
                intro γ hγ
                simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and] at hγ
                obtain ⟨p, hp⟩ := hγ
                have h1 : γ.degree ≤ (G p.1 p.2).totalDegree := by
                  have := le_totalDegree hp
                  rwa [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype γ (fun _ e => e) (fun _ => rfl)]
                have h2 : (G p.1 p.2).totalDegree ≤ degMat G :=
                  Finset.le_sup (f := fun p : Fin q × Fin q => (G p.1 p.2).totalDegree) (Finset.mem_univ p)
                have h3 : degMat G ≤ 2 * dG G := by unfold dG; omega
                omega
              have hev : ∀ (a' : Fin n → ℝ) κ κ', eval a' (G κ κ') = ∑ γ ∈ suppMat G, eval a' (monomial γ (1:ℝ)) * coeff γ (G κ κ') := by
                intro a' κ κ'
                conv_lhs => rw [(G κ κ').as_sum, map_sum]
                have hs : (G κ κ').support ⊆ suppMat G := by
                  intro γ hγ
                  simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨(κ, κ'), hγ⟩
                rw [← Finset.sum_subset hs]
                · apply Finset.sum_congr rfl
                  intro γ _
                  simp [eval_monomial, mul_comm]
                · intro γ _ hγ
                  rw [MvPolynomial.notMem_support_iff.1 hγ, mul_zero]
              have hentry : ∀ p p', locMat (t - dG G) G S p p' = ∑ a' ∈ A,
                  (eval a' (monomial p.1.1 (1:ℝ)) * eval a' (monomial p'.1.1 (1:ℝ)) * inner ℝ (w p.2.1 a') (w p'.2.1 a')) * eval a' (G p.2.2 p'.2.2) := by
                intro p p'
                simp only [locMat, Matrix.of_apply]
                simp only [hev, Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro γ hγ
                have hp := (hmono _ _).1 p.1.2
                have hp' := (hmono _ _).1 p'.1.2
                have hg := hdeg γ hγ
                rw [hSf _ _ _ (by simp only [map_add]; omega), Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro a' _
                rw [hmonmul, hmonmul]
                ring
              have hnn := hLt.dotProduct_mulVec_nonneg (fun p => c (p.1, p.2.1) * z p.2.2)
              have hform : star (fun p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) => c (p.1, p.2.1) * z p.2.2) ⬝ᵥ
                  (locMat (t - dG G) G S *ᵥ (fun p => c (p.1, p.2.1) * z p.2.2)) =
                  ∑ a' ∈ A, (star z ⬝ᵥ (G.map (eval a') *ᵥ z)) * inner ℝ (ω a') (ω a') := by
                have e1 : ∀ F : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) → ℝ,
                    ∑ p, F p = ∑ r : (monos (σ := Fin n) (t - dG G)) × Fin m, ∑ κ, F (r.1, (r.2, κ)) := by
                  intro F
                  rw [← Equiv.sum_comp (Equiv.prodAssoc _ _ _) F, Fintype.sum_prod_type]
                  rfl
                have e2 : star (fun p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) => c (p.1, p.2.1) * z p.2.2) ⬝ᵥ
                  (locMat (t - dG G) G S *ᵥ (fun p => c (p.1, p.2.1) * z p.2.2)) =
                    ∑ a' ∈ A, ∑ p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q), ∑ p' : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q),
                    (c (p.1, p.2.1) * z p.2.2) * (((eval a' (monomial p.1.1 (1:ℝ)) * eval a' (monomial p'.1.1 (1:ℝ)) * inner ℝ (w p.2.1 a') (w p'.2.1 a')) * eval a' (G p.2.2 p'.2.2)) * (c (p'.1, p'.2.1) * z p'.2.2)) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro p _
                  rw [Finset.sum_comm, Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p' _
                  rw [hentry, Finset.sum_mul, Finset.mul_sum]
                rw [e2]
                apply Finset.sum_congr rfl
                intro a' _
                rw [e1]
                simp only [e1]
                have e3 : (inner ℝ (ω a') (ω a') : ℝ) = ∑ r, ∑ r', (c r * eval a' (monomial r.1.1 (1:ℝ))) * ((c r' * eval a' (monomial r'.1.1 (1:ℝ))) * inner ℝ (w r.2 a') (w r'.2 a')) := by
                  rw [hω, sum_inner]
                  apply Finset.sum_congr rfl
                  intro r _
                  rw [inner_sum]
                  apply Finset.sum_congr rfl
                  intro r' _
                  rw [inner_smul_left, inner_smul_right]; simp
                have e4 : star z ⬝ᵥ (G.map (eval a') *ᵥ z) = ∑ κ, ∑ κ', z κ * (eval a' (G κ κ') * z κ') := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.map_apply, Finset.mul_sum]
                rw [e3, e4, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r _
                rw [Finset.sum_comm, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r' _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro κ _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro κ' _
                ring
              rw [hform, Finset.sum_eq_single a] at hnn
              · have hpos : (0:ℝ) < inner ℝ (ω a) (ω a) := by
                  rw [hωa]; exact real_inner_self_pos.2 hwne
                exact nonneg_of_mul_nonneg_left hnn hpos
              · intro a' ha' hne
                rw [hzero a' ha' hne, inner_zero_left, mul_zero]
              · exact fun h => absurd ha h
            set A' := A.filter (fun a => ∃ j, w j a ≠ 0) with hA'
            refine ⟨{ r := A'.card, pts := fun i => (A'.equivFin.symm i).1, 
                      W := fun i => Matrix.of fun j j' => inner ℝ (w j (A'.equivFin.symm i).1) (w j' (A'.equivFin.symm i).1)
                      inj := ?_, mem := ?_, psd := ?_ }, ?_⟩
            · intro i i' h
              exact A'.equivFin.symm.injective (Subtype.ext h)
            · intro i
              obtain ⟨h1, j, h2⟩ := Finset.mem_filter.1 (A'.equivFin.symm i).2
              exact hmemX _ h1 j h2
            · intro i
              exact Matrix.posSemidef_gram ℝ (fun j => w j (A'.equivFin.symm i).1)
            · intro α hα
              ext j j'
              rw [hSf α j j' ((hmono _ _).1 hα)]
              simp only [AtomicMeasure.moments, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
              rw [Equiv.sum_comp A'.equivFin.symm (fun x : A' => eval x.1 (monomial α (1:ℝ)) * inner ℝ (w j x.1) (w j' x.1)),
                Finset.sum_coe_sort A' (fun a => eval a (monomial α (1:ℝ)) * inner ℝ (w j a) (w j' a))]
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro a ha hna
              have : w j a = 0 := by
                by_contra h
                exact hna (Finset.mem_filter.2 ⟨ha, j, h⟩)
              rw [this, inner_zero_left, mul_zero]
          classical
          obtain ⟨⟨hSMM, hS1⟩, hSmin⟩ := hS
          obtain ⟨htκ, htk, hrank⟩ := hFEC
          have he : ∀ {ι : Type} [Fintype ι] (H : Matrix ι ι (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) (a b : ι),
              eval x (H a b) = ∑ α ∈ suppMat H, coeff α (H a b) * eval x (monomial α (1:ℝ)) := by
            intro ι _ H x a b
            simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
            rw [MvPolynomial.eval_eq]
            apply Finset.sum_subset
            · intro α hα
              simp only [suppMat, Finset.mem_biUnion]
              exact ⟨(a, b), Finset.mem_univ _, hα⟩
            · intro α _ hα
              rw [MvPolynomial.notMem_support_iff.mp hα]; simp
          have hR : ∀ (H : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (r : ℕ)
              (pts : Fin r → Fin n → ℝ) (W : Fin r → Matrix (Fin m) (Fin m) ℝ),
              riesz (fun α => ∑ i, eval (pts i) (monomial α (1:ℝ)) • W i) H
                = ∑ i, Matrix.trace (H.map (eval (pts i)) * W i) := by
            intro H r pts W
            simp only [riesz, coeffMat, Matrix.trace, Matrix.mul_apply, Matrix.map_apply, Matrix.diag,
              Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, he, Finset.mul_sum, Finset.sum_mul]
            calc _ = ∑ a, ∑ b, ∑ i, ∑ α ∈ suppMat H,
                  coeff α (H a b) * (eval (pts i) (monomial α (1:ℝ)) * W i b a) := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_comm]
              _ = _ := by
                    symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
                    refine Finset.sum_congr rfl fun i _ => ?_
                    refine Finset.sum_congr rfl fun α _ => ?_
                    ring
          have hmul : ∀ (x : Fin n → ℝ) (α β : Fin n →₀ ℕ), eval x (monomial (α + β) (1:ℝ)) =
              eval x (monomial α (1:ℝ)) * eval x (monomial β (1:ℝ)) := by
            intro x α β
            rw [← map_mul, monomial_mul, mul_one]
          have hDirac : ∀ x ∈ Xset G, ∀ u : Fin m → ℝ, ∑ i, u i ^ 2 = 1 →
              riesz S F ≤ u ⬝ᵥ F.map (eval x) *ᵥ u := by
            intro x hx u hu
            set S' : MatSeq (Fin n) (Fin m) := fun α => eval x (monomial α (1:ℝ)) • vecMulVec u u with hS'
            have hS'R : S' = fun α => ∑ i : Fin 1, eval ((fun _ => x) i) (monomial α (1:ℝ)) •
                (fun _ => vecMulVec u u) i := by
              funext α; simp [S']
            set w : (monos (σ := Fin n) k) × Fin m → ℝ := fun p => eval x (monomial p.1.1 (1:ℝ)) * u p.2
              with hw
            have hsymm : ∀ α : Fin n →₀ ℕ, α.degree ≤ 2 * k → (S' α).IsSymm := by
              intro α _
              simp [S', Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
            have hmom : (momentMat k S').PosSemidef := by
              have : momentMat k S' = vecMulVec w w := by
                ext p p'
                simp [momentMat, S', w, vecMulVec, hmul]; ring
              rw [this]
              simpa using posSemidef_vecMulVec_self_star w
            have hloc : (locMat (k - dG G) G S').PosSemidef := by
              set w2 : (monos (σ := Fin n) (k - dG G)) × Fin m → ℝ :=
                fun p => eval x (monomial p.1.1 (1:ℝ)) * u p.2 with hw2
              set B : Matrix (Fin q) ((monos (σ := Fin n) (k - dG G)) × (Fin m × Fin q)) ℝ :=
                Matrix.of fun j p => if p.2.2 = j then w2 (p.1, p.2.1) else 0 with hB
              have : locMat (k - dG G) G S' = Bᴴ * G.map (eval x) * B := by
                ext p p'
                simp only [locMat, S', B, w2, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Matrix.map_apply,
                  star_trivial, hmul]
                simp only [Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
                  Finset.sum_ite_eq', Finset.mem_univ, if_true]
                rw [he G x, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun γ _ => ?_
                ring
              rw [this]
              exact Matrix.PosSemidef.conjTranspose_mul_mul_same hx B
            have hfeas : LamPrimalFeasible G k S' := by
              refine ⟨⟨hsymm, hmom, hloc⟩, ?_⟩
              rw [hS'R, hR]
              simp [Matrix.map_one, sq] at hu ⊢
              simpa [dotProduct] using hu
            have h2 := hSmin S' hfeas
            rw [hS'R, hR] at h2
            simpa [Matrix.mul_vecMulVec, dotProduct_comm] using h2
          have hnorm : ∀ u : Fin m → ℝ, u ≠ 0 → ∃ uh : Fin m → ℝ, ∑ i, uh i ^ 2 = 1 ∧
              ∀ A : Matrix (Fin m) (Fin m) ℝ, uh ⬝ᵥ A *ᵥ uh = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ A *ᵥ u) := by
            intro u hu
            have hs : 0 < u ⬝ᵥ u := by
              rcases (show 0 ≤ u ⬝ᵥ u from Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)).lt_or_eq with h | h
              · exact h
              · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu
            refine ⟨(Real.sqrt (u ⬝ᵥ u))⁻¹ • u, ?_, ?_⟩
            · have : ∑ i, ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) i ^ 2 = (Real.sqrt (u ⬝ᵥ u))⁻¹ ^ 2 * (u ⬝ᵥ u) := by
                simp only [Pi.smul_apply, smul_eq_mul, dotProduct, sq]
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
              rw [this, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
            · intro A
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
                ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le]
          have hPSD : ∀ x ∈ Xset G,
              (F.map (eval x) - riesz S F • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
            intro x hx
            refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
            · ext a b
              simp [Matrix.sub_apply, Matrix.one_apply, eq_comm, hF.apply a b]
            · intro u
              simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
              by_cases hu : u = 0
              · simp [hu]
              obtain ⟨uh, huh, hA⟩ := hnorm u hu
              have h1 := hDirac x hx uh huh
              rw [hA] at h1
              have hs : 0 < u ⬝ᵥ u := by
                rcases (show 0 ≤ u ⬝ᵥ u from Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)).lt_or_eq with h | h
                · exact h
                · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu
              rw [le_inv_mul_iff₀ hs] at h1
              linarith
          have htr : ∀ M W : Matrix (Fin m) (Fin m) ℝ, M.PosSemidef → W.PosSemidef →
              0 ≤ Matrix.trace (M * W) := by
            intro M W hM hW
            obtain ⟨r, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hW
            rw [Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_nonneg fun l _ => ?_
            rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
            have := hM.dotProduct_mulVec_nonneg (v l)
            simpa [dotProduct_comm] using this
          have hRep : ∀ μ : AtomicMeasure m G, Represents μ t S →
              ∀ H : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ), degMat H ≤ 2 * t →
              riesz S H = ∑ i, Matrix.trace (H.map (eval (μ.pts i)) * μ.W i) := by
            intro μ hμ H hH
            rw [← hR H μ.r μ.pts μ.W]
            unfold riesz
            refine Finset.sum_congr rfl fun α hα => ?_
            have hαm : α ∈ monos (σ := Fin n) (2 * t) := by
              simp only [suppMat, Finset.mem_biUnion] at hα
              obtain ⟨⟨a, b⟩, _, hα⟩ := hα
              have h1 : α.degree ≤ 2 * t := (le_totalDegree hα).trans
                ((Finset.le_sup (f := fun p : Fin m × Fin m => (H p.1 p.2).totalDegree)
                  (Finset.mem_univ (a, b))).trans hH)
              simp only [monos, Finset.mem_filter, Finset.mem_Iic]
              refine ⟨?_, h1⟩
              intro i
              simp
              exact (Finsupp.le_degree i α).trans h1
            rw [← hμ α hαm]
            rfl
          have hFdeg : degMat F ≤ 2 * t := by
            have := le_max_left (degMat F) (degMat G)
            omega
          have h1deg : degMat (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) ≤ 2 * t := by
            refine (Finset.sup_le fun p _ => ?_).trans (Nat.zero_le _)
            simp only [Matrix.one_apply]
            split_ifs <;> simp
          have hcore : ∀ μ : AtomicMeasure m G, Represents μ t S → ∀ i,
              Matrix.trace ((F.map (eval (μ.pts i)) - riesz S F • (1 : Matrix (Fin m) (Fin m) ℝ)) * μ.W i) = 0 := by
            intro μ hμ
            have h1 := hRep μ hμ 1 h1deg
            rw [hS1] at h1
            have hsum : ∑ i, Matrix.trace ((F.map (eval (μ.pts i)) -
                riesz S F • (1 : Matrix (Fin m) (Fin m) ℝ)) * μ.W i) = 0 := by
              simp only [Matrix.sub_mul, Matrix.trace_sub, Finset.sum_sub_distrib, Matrix.smul_mul,
                Matrix.one_mul, Matrix.trace_smul, ← Finset.smul_sum]
              rw [← hRep μ hμ F hFdeg]
              simp only [Matrix.map_one (eval _) (map_zero _) (map_one _), Matrix.one_mul] at h1
              rw [← h1]; simp
            have hnn : ∀ i, 0 ≤ Matrix.trace ((F.map (eval (μ.pts i)) -
                riesz S F • (1 : Matrix (Fin m) (Fin m) ℝ)) * μ.W i) :=
              fun i => htr _ _ (hPSD _ (μ.mem i)) (μ.psd i)
            intro i
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum i (Finset.mem_univ i)
          have hiii : ∀ μ : AtomicMeasure m G, Represents μ t S →
              ∀ (i : Fin μ.r) (mi : ℕ) (v : Fin mi → Fin m → ℝ), IsRankOneDecomp (μ.W i) v →
                ∀ l, F.map (eval (μ.pts i)) *ᵥ v l = riesz S F • v l := by
            intro μ hμ i mi v hv l
            have h0 := hcore μ hμ i
            set M := F.map (eval (μ.pts i)) - riesz S F • (1 : Matrix (Fin m) (Fin m) ℝ) with hM
            have hMp := hPSD _ (μ.mem i)
            rw [hv, Matrix.mul_sum, Matrix.trace_sum] at h0
            have hterm : ∀ l, Matrix.trace (M * vecMulVec (v l) (v l)) = v l ⬝ᵥ M *ᵥ v l := by
              intro l
              rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
            simp only [hterm] at h0
            have hnn : ∀ l, 0 ≤ v l ⬝ᵥ M *ᵥ v l := fun l => by
              simpa using hMp.dotProduct_mulVec_nonneg (v l)
            have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l)).mp h0 l (Finset.mem_univ l)
            have hz2 : M *ᵥ v l = 0 := (hMp.dotProduct_mulVec_zero_iff (v l)).mp (by simpa using hz)
            rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz2
            exact hz2
          have hi : ∃ μ : AtomicMeasure m G, Represents μ t S ∧ ∑ i, (μ.W i).trace = 1 := by
            have hdt : dG G ≤ t := by
              have : degMat G ≤ max (degMat F) (degMat G) := le_max_right _ _
              unfold dG
              omega
            obtain ⟨μ, hμ⟩ := flat G hG k t S hSMM hdG hdt htk hrank
            refine ⟨μ, hμ, ?_⟩
            have h1 := hRep μ hμ 1 h1deg
            rw [hS1] at h1
            simp only [Matrix.map_one (eval _) (map_zero _) (map_one _), Matrix.one_mul] at h1
            exact h1.symm
          have hls : lamstar F G = (riesz S F : EReal) := by
            apply le_antisymm
            · obtain ⟨μ, hμ, hsum⟩ := hi
              obtain ⟨i, hi0⟩ : ∃ i, (μ.W i).trace ≠ 0 := by
                by_contra h; push Not at h; simp [h] at hsum
              obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (μ.psd i)
              have hv' : IsRankOneDecomp (μ.W i) v := by simpa [IsRankOneDecomp] using hv
              obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
                by_contra h; push Not at h; apply hi0; rw [hv]; simp [h]
              have hev := hiii μ hμ i r v hv' l
              obtain ⟨uh, huh, hA⟩ := hnorm (v l) hl
              have hne : v l ⬝ᵥ v l ≠ 0 := fun h => hl (dotProduct_self_eq_zero.mp h)
              have hval : uh ⬝ᵥ F.map (eval (μ.pts i)) *ᵥ uh = riesz S F := by
                rw [hA, hev, dotProduct_smul, smul_eq_mul]; field_simp
              calc lamstar F G ≤ lamMin (F.map (eval (μ.pts i))) := iInf₂_le _ (μ.mem i)
                _ ≤ ((uh ⬝ᵥ F.map (eval (μ.pts i)) *ᵥ uh : ℝ) : EReal) := iInf₂_le uh huh
                _ = _ := by rw [hval]
            · exact le_iInf₂ fun x hx => le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hDirac x hx u hu)
          refine ⟨hi, ⟨?_, hls⟩, hiii⟩
          · have hlp : lamprimal F G k = (riesz S F : EReal) := by
              apply IsLeast.csInf_eq
              refine ⟨⟨S, ⟨hSMM, hS1⟩, rfl⟩, ?_⟩
              rintro r ⟨S', hS', rfl⟩
              exact EReal.coe_le_coe_iff.mpr (hSmin S' hS')
            rw [hlp, hls]
