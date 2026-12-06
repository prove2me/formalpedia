-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.locInv_core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:40.569071+00:00
-- url     : https://prove2.me/submissions/0518cdb7-fd13-49ff-9569-68a71c4d9070

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_e5.hex_15.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_integral_mul
import Theorems.hex_6d.hex_17.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_integral_subst
import Theorems.hex_06.hex_ea.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_atLogV_change
import Theorems.hex_93.hex_d4.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_conv
import Theorems.hex_49.hex_e0.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_entries
import Theorems.hex_cd.hex_7e.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_gram_change
import Theorems.hex_31.hex_3c.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_unitary_P
import Theorems.hex_26.hex_94.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_unitary_mat
import Theorems.hex_9b.hex_27.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_v_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
theorem solution (hU : UnitSubstLoc) (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hcc : IsCurveIdeal D cc)
    (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hin : jacobiSym (-(D.host.d : ℤ)) p = -1)
    (lam : Qbar →+* ℂ_[p]) (σ : ℂ_[p] →+* ℂ_[p]) (hσ : IsConjP D lam σ) {N N' r : ℕ}
    (b b' : Fin r → Matrix (Fin N') (Fin N) D.host.E) (A A' : Matrix (Fin r) (Fin r) ℂ_[p])
    (Q : Fin r → Fin r → D.host.E) (hQK : ∀ i j, Q i j ∈ D.host.K)
    (hQp : ∀ i j, ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : 𝓞 D.host.K, (s : D.host.E) * Q i j = ((c : D.host.K) : D.host.E))
    (hb' : ∀ j, b' j = ∑ i, Q i j • b i)
    (hA : ∀ i j, IsIntP (A i j) ∧
      A i j ∈ closure (Set.range fun x : D.host.K => lamC lam (D.host.φ₀ (x : D.host.E))))
    (hA' : ∀ i j, IsIntP (A' i j) ∧
      A' i j ∈ closure (Set.range fun x : D.host.K => lamC lam (D.host.φ₀ (x : D.host.E))))
    (hdet : ‖A.det‖ = 1)
    (hAu : ∀ i j, ∑ m, ∑ n, A i m * lamC lam (D.host.φ₀ ((hYY D (b m) (b n) : D.host.K) : D.host.E)) * σ (A j n) =
      if i = j then 1 else 0)
    (hA'u : ∀ i j, ∑ m, ∑ n, A' i m * lamC lam (D.host.φ₀ ((hYY D (b' m) (b' n) : D.host.K) : D.host.E)) * σ (A' j n) =
      if i = j then 1 else 0)
    (v v' : Fin r → (D.what₂.Tau × Fin N' × Fin N → ℂ_[p]))
    (hv : ∀ i k, v i k = ∑ m, A i m * lamC lam (embT D k.1 (b m k.2.1 k.2.2)))
    (hv' : ∀ i k, v' i k = ∑ m, A' i m * lamC lam (embT D k.1 (b' m k.2.1 k.2.2)))
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (hI : IntLocV D (tor0 D cc δ) p lam v F) :
    IntLocV D (tor0 D cc δ) p lam v' F := by
  set G : Matrix (Fin r) (Fin r) ℂ_[p] :=
    Matrix.of fun m n => lamC lam (D.host.φ₀ ((hYY D (b m) (b n) : D.host.K) : D.host.E)) with hGd
  set Qt : Matrix (Fin r) (Fin r) ℂ_[p] := Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m)) with hQt
  have hG' := gram_change D lam σ hσ b b' Q hQK hb'
  have hAm : A * G * (A.map σ)ᵀ = 1 := unitary_mat σ A G hAu
  have hA'm : A' * (Matrix.of fun m n => lamC lam (D.host.φ₀ ((hYY D (b' m) (b' n) : D.host.K) : D.host.E))) *
      (A'.map σ)ᵀ = 1 := unitary_mat σ A' _ hA'u
  rw [hG'] at hA'm
  have hdet0 : A.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    exact zero_ne_one hdet
  have hPu := unitary_P σ A A' G Qt hAm hA'm hdet0
  set P : Matrix (Fin r) (Fin r) ℂ_[p] := A' * Qt * A⁻¹ with hP
  have hvP : ∀ i k, v' i k = ∑ j, P i j * v j k := v_change D lam b b' Q hQK hb' A A' hdet0 v v' hv hv'
  have hPe := entries D lam A A' Q hQK hQp hA hA' hdet
  let M : Fin r → Fin r → ℂ_[p] × ℂ_[p] := fun i j => (P j i, σ (P j i))
  have hM : ∀ i j, M i j ∈ OKp D lam := fun i j => conv D lam σ hσ _ (hPe j i).1 (hPe j i).2
  have hrow : ∀ j j', ∑ i, P j i * σ (P j' i) = if j = j' then 1 else 0 := by
    intro j j'
    have h := congrFun (congrFun hPu j) j'
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hMu : ∀ j j', ∑ i, M i j * (M i j').swap = if j = j' then 1 else 0 := by
    intro j j'
    have e1 : (∑ i, M i j * (M i j').swap).1 = ∑ i, P j i * σ (P j' i) := by
      simp [M, Prod.fst_sum]
    have e2 : (∑ i, M i j * (M i j').swap).2 = ∑ i, P j' i * σ (P j i) := by
      simp only [M, Prod.snd_sum, Prod.snd_mul, Prod.snd_swap]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine Prod.ext ?_ ?_
    · rw [e1, hrow]
      by_cases h : j = j' <;> simp [h]
    · rw [e2, hrow]
      by_cases h : j = j' <;> simp [h, eq_comm]
  intro C wq hC hW
  obtain ⟨S, hS0, hSI, hSl, V, hV, hPV⟩ := hU D cc δ hcc hδ p hp5 hin lam C wq hC hW r M hM hMu
  have hSs : MvPowerSeries.HasSubst S := MvPowerSeries.hasSubst_of_constantCoeff_zero hS0
  have key := atLogV_change D lam (lamOf D cc δ) C wq v v' P hvP S hS0 (fun j => hSl j) F
  show IntegralMv (atLogV D lam (lamOf D cc δ) C wq v' F * ePh lam (lamOf D cc δ) C wq r)
  rw [key, hPV, ← mul_assoc, ← MvPowerSeries.subst_mul hSs]
  exact integral_mul (integral_subst S hS0 hSI (hI C wq hC hW)) hV
