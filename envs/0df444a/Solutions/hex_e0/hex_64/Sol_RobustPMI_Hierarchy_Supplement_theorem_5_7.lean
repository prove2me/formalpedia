-- Prove2me | solution 1 for RobustPMI.Hierarchy.Supplement.theorem_5_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:47:17.175237+00:00
-- url     : https://prove2.me/submissions/7dfe7468-879b-4d1b-b879-b79373692ed4

import Mathlib
import Definitions.hex_e8.hex_14.Def_RobustPMI_Hierarchy_Model
import Definitions.hex_55.hex_66.Def_RobustPMI_Hierarchy_Supplement_Model

open RobustPMI
open RobustPMI.Hierarchy
open RobustPMI.Hierarchy.Supplement

open MvPolynomial Matrix Filter Topology
set_option maxHeartbeats 0

/-- Theorem 5.7 (p. 31): let `s^{(k,⋆)}` be a minimizer of (5.2) for some
`k ≥ max{⌈k_x/2⌉, ⌈k_y/2⌉}`.
(i) If `rank M_{⌈k_y/2⌉}(s^{(k,⋆)}) = 1`, then `f_k^dual ≥ f⋆` and the truncation
`ŝ^{(k,⋆)} = (s^{(k,⋆)}_α)_{|α| ≤ 2⌈k_y/2⌉}` admits a Dirac representing measure `δ_{y⋆}` for some
`y⋆ ∈ 𝒴`.
(ii) If moreover `(ρ⋆_k, S^{(k,⋆)})` is an optimal solution of (5.1) satisfying (5.3) (with
`d_G ≥ 1`) and `f_k^primal = f_k^dual`, then `f_k^primal = f_k^dual = f⋆` and every such `y⋆` is a
minimizer of (RPMIO). -/
theorem solution {ℓ n m q s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ)
    (θ : Fin s → MvPolynomial (Fin ℓ) ℝ)
    (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ))
    (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ))
    (hP : P.IsSymm) (hG : G.IsSymm) (hmin : ∃ y, IsGlobalMin f θ P G y)
    (k : ℕ) (hkx : (kx P G + 1) / 2 ≤ k) (hky : (ky f θ P + 1) / 2 ≤ k)
    (sv : (Fin ℓ →₀ ℕ) → ℝ) (hs : IsDualMinimizer5 f θ P G k sv) :
    ((momentMat ((ky f θ P + 1) / 2) (scalarSeq sv)).rank = 1 →
      (fstar f θ P G : EReal) ≤ fdual5 f θ P G k ∧
        ∃ ystar ∈ Yset θ, ∀ α ∈ monos (σ := Fin ℓ) (2 * ((ky f θ P + 1) / 2)),
          sv α = eval ystar (monomial α (1 : ℝ))) ∧
    (∀ (ρ : ℝ) (S : MatSeq (Fin n) (Fin m)), IsPrimalOpt5 f θ P G k ρ S →
      ∀ t₁ : ℕ, 1 ≤ dG G → FECAt (kx P G) G k t₁ S →
      (momentMat ((ky f θ P + 1) / 2) (scalarSeq sv)).rank = 1 →
      fprimal5 f θ P G k = fdual5 f θ P G k →
      fprimal5 f θ P G k = (fstar f θ P G : EReal) ∧
        fdual5 f θ P G k = (fstar f θ P G : EReal) ∧
        ∀ ystar ∈ Yset θ, (∀ α ∈ monos (σ := Fin ℓ) (2 * ((ky f θ P + 1) / 2)),
          sv α = eval ystar (monomial α (1 : ℝ))) → IsGlobalMin f θ P G ystar) := by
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
            have rieszL : ∀ {n m : ℕ} (F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)), ∃ L : MatSeq (Fin n) (Fin m) →ₗ[ℝ] ℝ, ∀ S, L S = riesz S F := by
              intro n m F
              refine ⟨∑ α ∈ suppMat F, (Matrix.traceLinearMap (Fin m) ℝ ℝ) ∘ₗ (LinearMap.mulLeft ℝ (coeffMat F α)) ∘ₗ (LinearMap.proj α), ?_⟩
              intro S
              simp [riesz]
            have rieszPL : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)), ∃ L : MatSeq (Fin n) (Fin m) →ₗ[ℝ] MvPolynomial (Fin ℓ) ℝ, ∀ S, L S = rieszP S P := by
              intro ℓ n m P
              choose L hL using fun F => rieszL (n := n) (m := m) F
              refine ⟨∑ β ∈ suppMat (Py P), (monomial β) ∘ₗ L (Pbeta P β), ?_⟩
              intro S
              simp [rieszP, hL]
            have rieszAtom : ∀ {n m : ℕ} (F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (a : Fin n → ℝ) (W : Matrix (Fin m) (Fin m) ℝ), riesz (fun α => eval a (monomial α (1:ℝ)) • W) F = trace (F.map (eval a) * W) := by
              intro n m F a W
              have : F.map (eval a) = ∑ α ∈ suppMat F, eval a (monomial α (1:ℝ)) • coeffMat F α := by
                ext i j
                simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, coeffMat]
                rw [MvPolynomial.eval_eq]
                rw [Finset.sum_subset (s₁ := (F i j).support) (s₂ := suppMat F)]
                · refine Finset.sum_congr rfl fun α _ => ?_
                  rw [eval_monomial, smul_eq_mul, Finsupp.prod, one_mul, mul_comm]
                · intro x hx
                  simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨(i,j), hx⟩
                · intro x _ hx
                  rw [MvPolynomial.notMem_support_iff.mp hx, zero_mul]
              rw [this, Finset.sum_mul, Matrix.trace_sum, riesz]
              refine Finset.sum_congr rfl fun α _ => ?_
              simp
            have pyEval : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (y : Fin ℓ → ℝ) (a : Fin n → ℝ), evalP P y a = ∑ β ∈ suppMat (Py P), eval y (monomial β (1:ℝ)) • (Pbeta P β).map (eval a) := by
              intro ℓ n m P y a
              ext i j
              simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, evalP, Pbeta, coeffMat]
              have h1 : eval (Sum.elim y a) (P i j) = eval₂ (eval a) y (Py P i j) := by
                simp only [Py, Matrix.map_apply]
                induction P i j using MvPolynomial.induction_on with
                | C r => rw [sumAlgEquiv_C_inl]; simp
                | add p q hp hq => simp [hp, hq]
                | mul_X p s hp =>
                  rw [map_mul, map_mul, eval₂_mul, hp]
                  congr 1
                  cases s with
                  | inl s => rw [sumAlgEquiv_X_inl]; simp
                  | inr s => rw [sumAlgEquiv_X_inr]; simp
              rw [h1, MvPolynomial.eval₂_eq]
              rw [Finset.sum_subset (s₁ := (Py P i j).support) (s₂ := suppMat (Py P))]
              · refine Finset.sum_congr rfl fun α _ => ?_
                rw [eval_monomial, smul_eq_mul, Finsupp.prod, one_mul, mul_comm]
              · intro x hx
                simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨(i,j), hx⟩
              · intro x _ hx
                rw [MvPolynomial.notMem_support_iff.mp hx, map_zero, zero_mul]
            have rieszPAtom : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (y : Fin ℓ → ℝ) (a : Fin n → ℝ) (W : Matrix (Fin m) (Fin m) ℝ), eval y (rieszP (fun α => eval a (monomial α (1:ℝ)) • W) P) = trace (evalP P y a * W) := by
              intro ℓ n m P y a W
              rw [pyEval, Finset.sum_mul, Matrix.trace_sum, rieszP, map_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [rieszAtom]
              simp [eval_monomial]
              ring
            have rieszDeg : ∀ {ℓ n m s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ) (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (S : MatSeq (Fin n) (Fin m)), (rieszP S P).totalDegree ≤ ky f θ P ∧ ∀ β ∈ suppMat (Py P), ∀ α ∈ suppMat (Pbeta P β), ∃ p : Fin m × Fin m, β.degree ≤ degY (P p.1 p.2) ∧ α.degree ≤ degX (P p.1 p.2) := by
              intro ℓ n m s f θ P S
              have hc : ∀ (p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ) (β : Fin ℓ →₀ ℕ) (α : Fin n →₀ ℕ), coeff α (coeff β (sumAlgEquiv ℝ (Fin ℓ) (Fin n) p)) ≠ 0 → ∃ δ ∈ p.support, (∀ j, δ (Sum.inl j) = β j) ∧ (∀ i, δ (Sum.inr i) = α i) := by
                intro p β α h
                refine ⟨Finsupp.sumFinsuppAddEquivProdFinsupp.symm (β, α), ?_, ?_, ?_⟩
                · rw [MvPolynomial.mem_support_iff]
                  convert h using 1
                  simp [sumAlgEquiv, coeff, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]
                · intro j; simp
                · intro j; simp
              have hdeg : ∀ β ∈ suppMat (Py P), ∀ α ∈ suppMat (Pbeta P β), ∃ p : Fin m × Fin m, β.degree ≤ degY (P p.1 p.2) ∧ α.degree ≤ degX (P p.1 p.2) := by
                intro β hβ α hα
                simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and, MvPolynomial.mem_support_iff] at hα
                obtain ⟨p, hp⟩ := hα
                obtain ⟨δ, hδ, h1, h2⟩ := hc _ _ _ hp
                refine ⟨p, ?_, ?_⟩
                · rw [Finsupp.degree_eq_sum]
                  simp only [← h1]
                  exact Finset.le_sup (f := fun α : (Fin ℓ ⊕ Fin n) →₀ ℕ => ∑ j, α (Sum.inl j)) hδ
                · rw [Finsupp.degree_eq_sum]
                  simp only [← h2]
                  exact Finset.le_sup (f := fun α : (Fin ℓ ⊕ Fin n) →₀ ℕ => ∑ j, α (Sum.inr j)) hδ
              refine ⟨?_, hdeg⟩
              refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
              by_cases hα : (suppMat (Pbeta P β)).Nonempty
              · obtain ⟨α, hα⟩ := hα
                obtain ⟨p, hp, -⟩ := hdeg β hβ α hα
                refine (totalDegree_monomial_le _ _).trans ?_
                refine le_trans ?_ (hp.trans ((Finset.le_sup (f := fun p : Fin m × Fin m => degY (P p.1 p.2)) (Finset.mem_univ p)).trans (le_trans (le_max_right _ _) (le_max_right _ _))))
                rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype]
                · simp
                · intro _; rfl
              · rw [Finset.not_nonempty_iff_eq_empty] at hα
                simp [riesz, hα]
            have rieszRep : ∀ {ℓ n m q : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (t : ℕ) (ht : (kx P G + 1) / 2 ≤ t) (S : MatSeq (Fin n) (Fin m)) (μ : AtomicMeasure m G) (hμ : Represents μ t S) (y : Fin ℓ → ℝ), eval y (rieszP S P) = ∑ i, trace (evalP P y (μ.pts i) * μ.W i) := by
              intro ℓ n m q P G t ht S μ hμ y
              obtain ⟨L, hL⟩ := rieszPL (ℓ := ℓ) (n := n) (m := m) P
              have hd := (rieszDeg (0 : MvPolynomial (Fin ℓ) ℝ) (fun _ : Fin 0 => 0) P S).2
              have hmem : ∀ α : Fin n →₀ ℕ, α.degree ≤ 2 * t → α ∈ monos (σ := Fin n) (2 * t) := by
                intro α h
                simp only [monos, Finset.mem_filter, Finset.mem_Iic]
                refine ⟨fun i => ?_, h⟩
                simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
                exact (Finsupp.le_degree i α).trans h
              have h1 : rieszP S P = rieszP μ.moments P := by
                unfold rieszP
                refine Finset.sum_congr rfl fun β hβ => ?_
                congr 1
                unfold riesz
                refine Finset.sum_congr rfl fun α hα => ?_
                rw [hμ α]
                apply hmem
                obtain ⟨p, -, hp⟩ := hd β hβ α hα
                have h3 : degX (P p.1 p.2) ≤ kx P G := le_trans (Finset.le_sup (f := fun p : Fin m × Fin m => degX (P p.1 p.2)) (Finset.mem_univ p)) (le_max_left _ _)
                omega
              have h2 : μ.moments = ∑ i, (fun α => eval (μ.pts i) (monomial α (1:ℝ)) • μ.W i : MatSeq (Fin n) (Fin m)) := by
                funext α
                simp only [AtomicMeasure.moments, Finset.sum_apply]
              rw [h1, h2, ← hL, map_sum, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hL, rieszPAtom]
            set d := (ky f θ P + 1) / 2 with hd
            obtain ⟨⟨hMT, hH1, hQM⟩, hopt⟩ := hs
            have hky2 : ky f θ P ≤ 2 * d := by omega
            -- membership in `monos`
            have hmem : ∀ (e : ℕ) (α : Fin ℓ →₀ ℕ), α ∈ monos (σ := Fin ℓ) e ↔ α.degree ≤ e := by
              intro e α
              unfold monos
              rw [Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
              intro h i
              calc α i ≤ α.degree := by
                    rw [Finsupp.degree_eq_sum]
                    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                _ ≤ e := h
                _ = _ := by simp
            have hdegle : ∀ (h : MvPolynomial (Fin ℓ) ℝ) (α : Fin ℓ →₀ ℕ), α ∈ h.support →
                α.degree ≤ h.totalDegree := by
              intro h α hα
              have := le_totalDegree hα
              rw [Finsupp.degree_apply]; exact this
            -- the dual value
            have hdual : fdual5 f θ P G k = ((Hs sv f : ℝ) : EReal) := by
              apply le_antisymm
              · exact sInf_le ⟨sv, ⟨hMT, hH1, hQM⟩, rfl⟩
              · apply le_sInf
                rintro r ⟨v, hv, rfl⟩
                exact EReal.coe_le_coe_iff.2 (hopt v hv)
            -- QM membership gives PSD on X
            have hQMgen : ∀ {N Q M : ℕ} (G : Matrix (Fin Q) (Fin Q) (MvPolynomial (Fin N) ℝ)),
                G.IsSymm → ∀ (F : Matrix (Fin M) (Fin M) (MvPolynomial (Fin N) ℝ)), F ∈ QM k G →
                ∀ x : Fin N → ℝ, (G.map (eval x)).PosSemidef → (F.map (eval x)).PosSemidef := by
              intro N Q M G hG F hF x hx
              obtain ⟨S0, S1, ⟨L0, T0, hT0⟩, ⟨L1, T1, hT1⟩, -, -, rfl⟩ := hF
              have hg : (G.map (eval x)).PosSemidef := hx
              set g := G.map (eval x) with hgdef
              set t := T1.map (eval x) with htdef
              have hgs : ∀ a b, g a b = g b a := fun a b => by
                simp only [hgdef, Matrix.map_apply]; rw [← hG.apply b a]
              have hentry : ∀ j k, (pairM S1 G).map (eval x) j k =
                  ∑ a, ∑ b, (∑ l, t l (k, b) * t l (j, a)) * g b a := by
                intro j k
                subst hT1
                simp only [pairM, trBlocks, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
                  Matrix.transpose_apply, Matrix.kroneckerMap_apply, map_sum, map_mul, htdef, hgdef,
                  Fintype.sum_prod_type, Matrix.one_apply]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_eq_single k]
                · refine Finset.sum_congr rfl fun b _ => ?_
                  simp [Finset.sum_mul]
                · intro i _ hik; simp [hik]
                · simp
              have h0 : (S0.map (eval x)).PosSemidef := by
                subst hT0
                rw [Matrix.map_mul, Matrix.transpose_map]
                have := Matrix.posSemidef_conjTranspose_mul_self (T0.map (eval x))
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
              have h1 : ((pairM S1 G).map (eval x)).PosSemidef := by
                have heq : (pairM S1 G).map (eval x) =
                    ∑ l, (Matrix.of fun j a => t l (j, a)) * g * (Matrix.of fun j a => t l (j, a))ᴴ := by
                  ext j k
                  rw [hentry, Matrix.sum_apply]
                  simp_rw [Finset.sum_mul]
                  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial,
                    Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  rw [hgs a b]; ring
                rw [heq]
                exact Matrix.posSemidef_sum _ fun l _ => hg.mul_mul_conjTranspose_same _
              rw [Matrix.map_add _ (map_add (eval x))]
              exact h0.add h1
            -- degree bound for P(·, x)
            have hPdeg : ∀ (p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ) (x : Fin n → ℝ),
                (map (eval x) (sumAlgEquiv ℝ (Fin ℓ) (Fin n) p)).totalDegree ≤ degY p := by
              intro p x
              have hid : map (eval x) (sumAlgEquiv ℝ (Fin ℓ) (Fin n) p) =
                  eval₂ (algebraMap ℝ (MvPolynomial (Fin ℓ) ℝ)) (Sum.elim X fun i => C (x i)) p := by
                induction p using MvPolynomial.induction_on with
                | C a => simp [sumAlgEquiv_C_inl]
                | add p q hp hq => simp [hp, hq]
                | mul_X p i hp =>
                  rcases i with i | i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
              rw [hid, eval₂_eq]
              refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
              refine (totalDegree_mul _ _).trans ?_
              rw [algebraMap_eq, totalDegree_C, zero_add]
              refine (totalDegree_finsetProd _ _).trans ?_
              refine le_trans ?_ (Finset.le_sup (f := fun α : Fin ℓ ⊕ Fin n →₀ ℕ => ∑ j, α (Sum.inl j)) hα)
              calc ∑ i ∈ α.support, ((Sum.elim X fun i => C (x i)) i ^ α i : MvPolynomial (Fin ℓ) ℝ).totalDegree
                  ≤ ∑ i, α i * ((Sum.elim X fun i => C (x i)) i : MvPolynomial (Fin ℓ) ℝ).totalDegree :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
                      |>.trans' (Finset.sum_le_sum fun i _ => totalDegree_pow _ _)
                _ ≤ ∑ j, α (Sum.inl j) := by
                    rw [Fintype.sum_sum_type]
                    simp only [Sum.elim_inl, Sum.elim_inr, totalDegree_C, mul_zero, Finset.sum_const_zero,
                      add_zero, totalDegree_X, mul_one, le_refl]
            have hevalP : ∀ (p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ) (y : Fin ℓ → ℝ) (x : Fin n → ℝ),
                eval (Sum.elim y x) p = eval y (map (eval x) (sumAlgEquiv ℝ (Fin ℓ) (Fin n) p)) := by
              intro p y x
              induction p using MvPolynomial.induction_on with
              | C a => simp [sumAlgEquiv_C_inl]
              | add p q hp hq => simp [hp, hq]
              | mul_X p i hp =>
                rcases i with i | i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
            -- generic consequences of a Dirac representation
            have hGen : ∀ y : Fin ℓ → ℝ, (∀ α ∈ monos (σ := Fin ℓ) (2 * d),
                sv α = eval y (monomial α (1 : ℝ))) →
                (∀ h : MvPolynomial (Fin ℓ) ℝ, h.totalDegree ≤ 2 * d → Hs sv h = eval y h) := by
              intro y hy h hh
              conv_rhs => rw [h.as_sum]
              rw [Hs, map_sum]
              refine Finset.sum_congr rfl fun α hα => ?_
              rw [hy α ((hmem _ _).2 ((hdegle h α hα).trans hh))]
              simp [eval_monomial]
            have hFeas : ∀ y ∈ Yset θ, (∀ α ∈ monos (σ := Fin ℓ) (2 * d),
                sv α = eval y (monomial α (1 : ℝ))) → y ∈ Feasible θ P G := by
              intro y hyY hy
              refine ⟨hyY, fun x hx => ?_⟩
              have h1 := hQMgen G hG _ hQM x hx
              convert h1 using 1
              ext i j
              rw [evalP, Matrix.map_apply, hevalP]
              set hp := map (eval x) (sumAlgEquiv ℝ (Fin ℓ) (Fin n) (P i j)) with hhp
              have hdeg : hp.totalDegree ≤ 2 * d := by
                refine (hPdeg _ _).trans (le_trans ?_ hky2)
                refine le_trans ?_ (le_max_right _ _)
                refine le_trans ?_ (le_max_right _ _)
                exact Finset.le_sup (f := fun p : Fin m × Fin m => degY (P p.1 p.2)) (Finset.mem_univ (i, j))
              rw [← hGen y hy hp hdeg, Hs]
              simp only [HsP, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eval,
                Pbeta, coeffMat, Py, smul_eq_mul]
              refine (Finset.sum_subset (f := fun β => coeff β hp * sv β) ?_ ?_).trans
                (Finset.sum_congr rfl fun β _ => ?_)
              · intro β hβ
                simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                refine ⟨(i, j), ?_⟩
                simp only [Matrix.map_apply]
                exact support_map_subset _ _ hβ
              · intro β _ hβ
                rw [notMem_support_iff] at hβ
                simp [hβ]
              · simp only [hhp, coeff_map]; ring
            have hmono : ∀ a b : Fin ℓ →₀ ℕ, monomial (a + b) (1 : ℝ) = monomial a 1 * monomial b 1 := by
              intro a b; rw [monomial_mul, one_mul]
            -- sv 0 = 1
            have hsv0 : sv 0 = 1 := by
              simpa [Hs] using hH1
            -- the part common to (i) and (ii): rank one gives a Dirac representation
            have hRank : (momentMat d (scalarSeq sv)).rank = 1 →
                ∃ ystar ∈ Yset θ, ∀ α ∈ monos (σ := Fin ℓ) (2 * d),
                  sv α = eval ystar (monomial α (1 : ℝ)) := by
              intro hr
              have hminor : ∀ a b c e, momentMat d (scalarSeq sv) a b * momentMat d (scalarSeq sv) c e =
                  momentMat d (scalarSeq sv) a e * momentMat d (scalarSeq sv) c b := by
                have h := hr
                unfold Matrix.rank at h
                rw [finrank_eq_one_iff'] at h
                obtain ⟨u, -, hu⟩ := h
                have hcol : ∀ b, ∃ t : ℝ, ∀ a, momentMat d (scalarSeq sv) a b = t * (u : _ → ℝ) a := by
                  intro b
                  obtain ⟨t, ht⟩ := hu ⟨(momentMat d (scalarSeq sv)).mulVecLin (Pi.single b 1),
                    LinearMap.mem_range_self _ _⟩
                  refine ⟨t, fun a => ?_⟩
                  have := congrArg (fun w : LinearMap.range (momentMat d (scalarSeq sv)).mulVecLin =>
                    (w : _ → ℝ) a) ht
                  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
                    Matrix.mulVec_single_one] at this
                  rw [this]; rfl
                intro a b c e
                obtain ⟨tb, hb⟩ := hcol b
                obtain ⟨te, he⟩ := hcol e
                rw [hb, he, hb, he]; ring
              have h0mem : (0 : Fin ℓ →₀ ℕ) ∈ monos (σ := Fin ℓ) d := (hmem _ _).2 (by simp)
              have hmul : ∀ α β : Fin ℓ →₀ ℕ, α.degree ≤ d → β.degree ≤ d → sv (α + β) = sv α * sv β := by
                intro α β hα hβ
                have := hminor (⟨α, (hmem _ _).2 hα⟩, 0) (⟨β, (hmem _ _).2 hβ⟩, 0) (⟨0, h0mem⟩, 0)
                  (⟨0, h0mem⟩, 0)
                simp only [momentMat, scalarSeq, Matrix.of_apply, add_zero, zero_add, hsv0, mul_one] at this
                exact this
              set ystar : Fin ℓ → ℝ := fun j => sv (Finsupp.single j 1) with hystar
              have hC : ∀ N, ∀ α : Fin ℓ →₀ ℕ, α.degree = N → N ≤ d →
                  sv α = eval ystar (monomial α (1 : ℝ)) := by
                intro N
                induction N with
                | zero =>
                  intro α hα _
                  have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
                  subst this; simp [hsv0]
                | succ N ih =>
                  intro α hα hN
                  have hne : α ≠ 0 := by rintro rfl; simp at hα
                  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
                    by_contra hc; push Not at hc; exact hne (Finsupp.ext hc)
                  have hle : Finsupp.single j 1 ≤ α := Finsupp.single_le_iff.2 (by omega)
                  set β := α - Finsupp.single j 1 with hβ
                  have hαβ : α = Finsupp.single j 1 + β := (add_tsub_cancel_of_le hle).symm
                  have hβdeg : β.degree = N := by
                    have := congrArg Finsupp.degree hαβ
                    rw [map_add, Finsupp.degree_single] at this; omega
                  rw [hαβ, hmul _ _ (by simp; omega) (by omega), ih β hβdeg (by omega),
                    hmono, map_mul]
                  simp [ystar, eval_monomial]
              have hD : ∀ α : Fin ℓ →₀ ℕ, α.degree ≤ 2 * d → sv α = eval ystar (monomial α (1 : ℝ)) := by
                intro α hα
                have hsplit : ∀ (c : ℕ), c ≤ α.degree → ∃ β ≤ α, β.degree = c := by
                  intro c hc
                  induction c with
                  | zero => exact ⟨0, bot_le, by simp⟩
                  | succ c ih =>
                    obtain ⟨β, hβ, hβd⟩ := ih (by omega)
                    have hne : β ≠ α := by rintro rfl; omega
                    obtain ⟨j, hj⟩ : ∃ j, β j < α j := by
                      by_contra h; push Not at h; exact hne (le_antisymm hβ h)
                    refine ⟨β + Finsupp.single j 1, ?_, by simp [hβd]⟩
                    intro i
                    by_cases hij : i = j
                    · subst hij; simp; omega
                    · simp [Ne.symm hij]; exact hβ i
                obtain ⟨β, hβ, hβd⟩ := hsplit (min d α.degree) (min_le_right _ _)
                set γ := α - β with hγ
                have hαβ : α = β + γ := (add_tsub_cancel_of_le hβ).symm
                have hγd : γ.degree = α.degree - β.degree := by
                  have := congrArg Finsupp.degree hαβ
                  rw [map_add] at this; omega
                rw [hαβ, hmul _ _ (by omega) (by omega), hC _ β rfl (by omega), hC _ γ rfl (by omega),
                  hmono, map_mul]
              refine ⟨ystar, ?_, fun α hα => hD α ((hmem _ _).1 hα)⟩
              intro j
              obtain ⟨-, -, hloc⟩ := hMT
              have h0m : (0 : Fin ℓ →₀ ℕ) ∈ monos (σ := Fin ℓ) (k - dG (Matrix.diagonal θ)) :=
                (hmem _ _).2 (by simp)
              have := hloc.diag_nonneg (i := (⟨0, h0m⟩, (0, j)))
              have hθ : (θ j).totalDegree ≤ 2 * d := by
                refine le_trans ?_ hky2
                refine le_trans ?_ (le_max_right _ _)
                refine le_trans ?_ (le_max_left _ _)
                exact Finset.le_sup (f := fun j => (θ j).totalDegree) (Finset.mem_univ j)
              rw [← hGen ystar (fun α hα => hD α ((hmem _ _).1 hα)) _ hθ, Hs]
              simp only [locMat, scalarSeq, Matrix.of_apply, add_zero, zero_add, Matrix.diagonal_apply_eq]
                at this
              refine this.trans_eq ((Finset.sum_congr rfl fun γ _ => mul_comm _ _).trans
                (Finset.sum_subset (f := fun γ => coeff γ (θ j) * sv γ) ?_ ?_).symm)
              · intro γ hγ
                simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨(j, j), by simpa using hγ⟩
              · intro γ _ hγ
                rw [notMem_support_iff] at hγ
                simp [hγ]
            obtain ⟨y0, hy0feas, hy0min⟩ := hmin
            have hfstar : fstar f θ P G = eval y0 f := by
              apply le_antisymm
              · exact csInf_le ⟨eval y0 f, by rintro _ ⟨y, hy, rfl⟩; exact hy0min y hy⟩ ⟨y0, hy0feas, rfl⟩
              · exact le_csInf ⟨_, y0, hy0feas, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hy0min y hy)
            have hfdeg : f.totalDegree ≤ 2 * d := le_trans (le_max_left _ _) hky2
            refine ⟨fun hr => ?_, fun ρ S hopt5 t₁ hdG hfec hr heq => ?_⟩
            · obtain ⟨ystar, hY, hrep⟩ := hRank hr
              refine ⟨?_, ystar, hY, hrep⟩
              rw [hdual, hfstar, EReal.coe_le_coe_iff, hGen ystar hrep f hfdeg]
              exact hy0min ystar (hFeas ystar hY hrep)
            · obtain ⟨hSMM, hcert, hρ⟩ := hopt5
              -- the flat extension step: `S` has a finitely atomic representing measure on `𝒳`
              -- OPEN: needs the matrix flat-extension theorem (not in Mathlib) to show
              -- 0 ≤ 𝓛_S(P(y, ·)) for y feasible; everything else below is checked.
              have hQT : ∀ h ∈ QTheta k θ, ∀ y ∈ Yset θ, 0 ≤ eval y h := by
                intro h hh y hy
                have hps := hQMgen (Matrix.diagonal θ) (Matrix.isSymm_diagonal θ) _ hh y (by
                  rw [Matrix.diagonal_map (map_zero _)]
                  exact Matrix.PosSemidef.diagonal (fun j => hy j))
                simpa using hps.diag_nonneg (i := 0)
              obtain ⟨ht1, htk, hrank⟩ := hfec
              have hdt : dG G ≤ t₁ := by
                have : degMat G ≤ kx P G := le_max_right _ _
                unfold dG
                omega
              obtain ⟨μ0, hμ0⟩ := flat G hG k t₁ S hSMM hdG hdt htk hrank
              have hpos : ∀ y ∈ Feasible θ P G, 0 ≤ eval y (rieszP S P) := by
                intro y hy
                rw [rieszRep P G t₁ ht1 S μ0 hμ0 y]
                refine Finset.sum_nonneg fun i _ => ?_
                obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin m) (Fin m) ℝ, μ0.W i = Rᴴ * R := by
                  open scoped MatrixOrder in
                  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (μ0.psd i).nonneg
                rw [hR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
                exact ((hy.2 _ (μ0.mem i)).mul_mul_conjTranspose_same R).trace_nonneg
              have hkey : ∀ y ∈ Feasible θ P G, ρ ≤ eval y f := by
                intro y hy
                have h1 := hQT _ hcert y hy.1
                have h2 := hpos y hy
                simp only [map_sub, eval_C] at h1
                linarith
              have hρs : ρ = Hs sv f := by
                have := hρ.symm.trans (heq.trans hdual)
                exact_mod_cast this
              obtain ⟨ystar, hY, hrep⟩ := hRank hr
              have h1 : Hs sv f = eval ystar f := hGen ystar hrep f hfdeg
              have h2 : eval y0 f ≤ eval ystar f := hy0min ystar (hFeas ystar hY hrep)
              have h3 : ρ ≤ eval y0 f := hkey y0 hy0feas
              have hval : fstar f θ P G = ρ := by rw [hfstar]; linarith
              refine ⟨by rw [hρ, hval], by rw [hdual, hval, hρs], fun y hyY hyrep => ?_⟩
              refine ⟨hFeas y hyY hyrep, fun y' hy' => ?_⟩
              rw [← hGen y hyrep f hfdeg, ← hρs]
              exact hkey y' hy'
