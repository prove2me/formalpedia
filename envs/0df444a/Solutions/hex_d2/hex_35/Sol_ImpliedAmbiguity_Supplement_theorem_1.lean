-- Prove2me | solution 1 for ImpliedAmbiguity.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:01:03.889375+00:00
-- url     : https://prove2.me/submissions/39f3fe2f-1654-4bb7-aef3-c1736f8d4ef5

import Mathlib
import Definitions.hex_17.hex_5c.Def_ImpliedAmbiguity_excessReturn
import Definitions.hex_ba.hex_2f.Def_ImpliedAmbiguity_Supplement_Q
import Definitions.hex_a8.hex_3d.Def_ImpliedAmbiguity_Supplement_zeta

open Matrix

open ImpliedAmbiguity
open ImpliedAmbiguity.Supplement

/-- Hara & Honda, *Implied Ambiguity: Mean-Variance Efficiency and Pricing Errors*, working
paper (October 9, 2018; published version Management Science 2022, doi:10.1287/mnsc.2021.4097),
Theorem 1 (Optimal portfolio in terms of basis portfolios), pp.14–15, in the setting of §3, p.14
(`Σ_R ∈ S^N_++`, `0 ≤ Σ_M ≤ Σ_R`, `Q = Σ_R⁻¹Σ_M`, `ζ` as in (10)): if `µ − R_f 1 ≠ 0`, there are a
positive integer `K` and eigenvectors `v_1, …, v_K` of `Q` with distinct eigenvalues
`λ_1, …, λ_K` such that, for every `η > −1`, (11) `ζ(η) = ∑_{k=1}^K (1/(1 + λ_k η)) v_k`.

**Formalization Note.** The §3 setup prints "`Σ_X ∈ S^N_++` and `0 ≤ Σ_M ≤ Σ_X`"; `Σ_X` is a
misprint for `Σ_R` (Q and ζ are defined with `Σ_R` on the next lines, and §2.2, p.10 assumes
`Σ_R ∈ S^N_++`, `0 ≤ Σ_M ≤ Σ_R`). `S^N_++` is `Matrix.PosDef`, `0 ≤ Σ_M` is
`SigmaM.PosSemidef` and `Σ_M ≤ Σ_R` is `(SigmaR - SigmaM).PosSemidef` (p.10). An eigenvector of
`Q` with eigenvalue `λ ∈ ℝ` is a nonzero `v` with `Q *ᵥ v = λ • v`; "distinct" is injectivity of
`λ : Fin K → ℝ`. The eigen-decomposition is chosen once, for all `η > −1` simultaneously. -/
theorem solution {N : ℕ} (SigmaR SigmaM : Matrix (Fin N) (Fin N) ℝ) (hSigmaR : SigmaR.PosDef)
    (hSigmaM : SigmaM.PosSemidef) (hMR : (SigmaR - SigmaM).PosSemidef)
    (μ : Fin N → ℝ) (Rf : ℝ) (hc : excessReturn μ Rf ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ ∃ (v : Fin K → Fin N → ℝ) (lam : Fin K → ℝ),
      Function.Injective lam ∧
      (∀ k, v k ≠ 0 ∧ Q SigmaR SigmaM *ᵥ v k = lam k • v k) ∧
      ∀ η : ℝ, -1 < η →
        zeta SigmaR SigmaM (excessReturn μ Rf) η = ∑ k, (1 / (1 + lam k * η)) • v k := by
          classical
          obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin N) (Fin N) ℝ, SigmaR = Bᴴ * B := by
            open scoped MatrixOrder in
            obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hSigmaR.posSemidef.nonneg
            exact ⟨y, by rw [hy, star_eq_conjTranspose]⟩
          have hBdet : IsUnit B.det := by
            have h := (isUnit_iff_isUnit_det _).mp hSigmaR.isUnit
            rw [hB, det_mul] at h
            exact isUnit_of_mul_isUnit_right h
          set Bi := B⁻¹ with hBi_def
          have hBBi : B * Bi = 1 := mul_nonsing_inv B hBdet
          have hBiB : Bi * B = 1 := nonsing_inv_mul B hBdet
          have hRinv : SigmaR⁻¹ = Bi * Biᴴ := by
            apply Matrix.inv_eq_right_inv
            rw [hB, Matrix.mul_assoc, ← Matrix.mul_assoc B, hBBi, Matrix.one_mul, ← conjTranspose_mul,
              hBiB, conjTranspose_one]
          set C := Biᴴ * SigmaM * Bi with hC_def
          have hC : C.PosSemidef := hSigmaM.conjTranspose_mul_mul_same Bi
          have hRR : Biᴴ * SigmaR * Bi = 1 := by
            rw [hB, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, hBBi, conjTranspose_one,
              Matrix.one_mul]
          have h1C : (1 - C).PosSemidef := by
            have := hMR.conjTranspose_mul_mul_same Bi
            rwa [Matrix.mul_sub, Matrix.sub_mul, hRR] at this
          have hQ : Q SigmaR SigmaM = Bi * C * B := by
            rw [Q, hRinv, hC_def]
            simp only [Matrix.mul_assoc, hBiB, Matrix.mul_one]
          set U : Matrix (Fin N) (Fin N) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) with hU_def
          set d := hC.1.eigenvalues with hd_def
          have hspec : C = U * diagonal d * star U := by
            have := hC.1.spectral_theorem
            rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at this
            exact this
          have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
          have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
          have hd0 : ∀ i, 0 ≤ d i := fun i => hC.eigenvalues_nonneg i
          have hd1 : ∀ i, d i ≤ 1 := by
            intro i
            have h := (h1C.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
            have : Uᴴ * (1 - C) * U = 1 - diagonal d := by
              rw [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, hspec]
              simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
              rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
            rw [this] at h
            simpa using h
          set P := Bi * U with hP_def
          set P' := star U * B with hP'_def
          have hPP' : P * P' = 1 := by
            rw [hP_def, hP'_def, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul, hBiB]
          have hP'P : P' * P = 1 := by
            rw [hP_def, hP'_def, Matrix.mul_assoc, ← Matrix.mul_assoc B, hBBi, Matrix.one_mul, hUU]
          have hQP : Q SigmaR SigmaM * P = P * diagonal d := by
            rw [hQ, hP_def, hspec]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc B, hBBi, Matrix.one_mul, hUU, Matrix.mul_one]
          clear_value P P' d
          set QQ := Q SigmaR SigmaM with hQQ
          set c := excessReturn μ Rf with hc_def
          clear_value QQ c
          let col : Fin N → Fin N → ℝ := fun i j => P j i
          have heig : ∀ i, QQ *ᵥ col i = d i • col i := by
            intro i; ext j
            have := congrFun (congrFun hQP j) i
            rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
            simpa [col, mulVec, dotProduct, mul_comm] using this
          set w := SigmaR⁻¹ *ᵥ c with hw
          set a := P' *ᵥ w with ha
          have hPcol : ∀ x : Fin N → ℝ, P *ᵥ x = ∑ i, x i • col i := by
            intro x; ext j
            simp [col, mulVec, dotProduct, Finset.sum_apply, mul_comm]
          have hzeta : ∀ η : ℝ, -1 < η →
              zeta SigmaR SigmaM c η = ∑ i, (1 / (1 + d i * η)) • (a i • col i) := by
            intro η hη
            have hpos : ∀ i, 0 < 1 + d i * η := by
              intro i
              rcases le_or_gt 0 η with h | h
              · nlinarith [hd0 i]
              · nlinarith [hd0 i, hd1 i]
            have hgP : (1 + η • QQ) * P = P * diagonal (fun i => 1 + d i * η) := by
              rw [Matrix.add_mul, Matrix.smul_mul, hQP, Matrix.one_mul]
              ext j i
              simp [mul_diagonal]
              ring
            have hinv : (1 + η • QQ)⁻¹ = P * diagonal (fun i => 1 / (1 + d i * η)) * P' := by
              apply Matrix.inv_eq_right_inv
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgP, Matrix.mul_assoc P, diagonal_mul_diagonal]
              have : (fun i => (1 + d i * η) * (1 / (1 + d i * η))) = fun _ => (1:ℝ) := by
                funext i; field_simp [(hpos i).ne']
              rw [this, diagonal_one, Matrix.mul_one, hPP']
            rw [zeta, ← hQQ, hinv, ← mulVec_mulVec, ← mulVec_mulVec, ← hw, ← ha, hPcol]
            apply Finset.sum_congr rfl
            intro i _
            rw [mulVec_diagonal, smul_smul, one_div, inv_mul_eq_div]
          have hw0 : w ≠ 0 := by
            intro h
            apply hc
            have hRdet : IsUnit SigmaR.det := (isUnit_iff_isUnit_det _).mp hSigmaR.isUnit
            have : SigmaR *ᵥ w = c := by
              rw [hw, mulVec_mulVec, mul_nonsing_inv _ hRdet, one_mulVec]
            rw [← this, h, mulVec_zero]
          set Λ := Finset.univ.image d with hΛ
          let V : ℝ → Fin N → ℝ := fun l => ∑ i ∈ Finset.univ.filter (fun i => d i = l), a i • col i
          have hVeig : ∀ l, QQ *ᵥ V l = l • V l := by
            intro l
            simp only [V, mulVec_sum, mulVec_smul, heig, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [(Finset.mem_filter.mp hi).2, smul_comm]
          have hgroup : ∀ η : ℝ, ∑ i, (1 / (1 + d i * η)) • (a i • col i)
              = ∑ l ∈ Λ, (1 / (1 + l * η)) • V l := by
            intro η
            rw [← Finset.sum_fiberwise_of_maps_to (g := d) (t := Λ)
              (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
            apply Finset.sum_congr rfl
            intro l _
            simp only [V, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [(Finset.mem_filter.mp hi).2]
          set T := Λ.filter (fun l => V l ≠ 0) with hT
          have hgroupT : ∀ η : ℝ, ∑ l ∈ Λ, (1 / (1 + l * η)) • V l
              = ∑ l ∈ T, (1 / (1 + l * η)) • V l := by
            intro η
            rw [hT, Finset.sum_filter_of_ne]
            intro x _ h hV
            apply h
            rw [hV, smul_zero]
          have hTne : T.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hTe
            apply hw0
            have h0 := hzeta 0 (by norm_num)
            rw [hgroup, hgroupT, hTe, Finset.sum_empty, zeta] at h0
            simpa [← hQQ, ← hw] using h0
          let e := T.orderIsoOfFin rfl
          refine ⟨T.card, Finset.card_pos.mpr hTne, fun k => V (e k : ℝ), fun k => (e k : ℝ), ?_, ?_, ?_⟩
          · intro x y h
            exact e.injective (Subtype.ext h)
          · intro k
            exact ⟨(Finset.mem_filter.mp (e k).2).2, hVeig _⟩
          · intro η hη
            rw [hzeta η hη, hgroup, hgroupT, ← Finset.sum_coe_sort T]
            exact (Equiv.sum_comp e.toEquiv (fun x : T => (1 / (1 + (x : ℝ) * η)) • V x)).symm
