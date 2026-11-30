-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.split_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:26:12.647821+00:00
-- url     : https://prove2.me/submissions/a6405652-76ab-4c54-81c7-dbbc02438084

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_b8.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_exists_coeff
import Theorems.hex_be.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_mem_span_self
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Subring Ω} {ϖ : Ω} {r N : ℕ} (L : Submodule R E) {v : Fin r → E}
    (hv : LinearIndependent Ω v) (hL : L = Submodule.span R (Set.range v)) (Jl : E →ₗ[Ω] (Fin N → Ω))
    (Rm : (Fin N → Ω) →ₗ[Ω] E) (h1 : ∀ k, Rm (Pi.single k 1) ∈ L)
    (h2 : ∀ w ∈ L, ∃ w' ∈ L, Rm (Jl w) = w + ϖ • w') :
    ∃ P : Matrix (Fin r) (Fin N) Ω, IntM R P ∧ CongM R ϖ (P * Mat Jl v) 1 := by
  classical
  have h1' : ∀ k, ∃ c : Fin r → Ω, (∀ i, c i ∈ R) ∧ Rm (Pi.single k 1) = ∑ i, c i • v i := fun k =>
    exists_coeff (hL ▸ h1 k)
  choose C hC hCe using h1'
  have h2' : ∀ i, ∃ d : Fin r → Ω, (∀ l, d l ∈ R) ∧ Rm (Jl (v i)) = v i + ϖ • ∑ l, d l • v l := by
    intro i
    obtain ⟨w', hw', e⟩ := h2 (v i) (hL ▸ mem_span_self v i)
    obtain ⟨d, hd, rfl⟩ := exists_coeff (hL ▸ hw')
    exact ⟨d, hd, e⟩
  choose D hD hDe using h2'
  set P : Matrix (Fin r) (Fin N) Ω := fun i k => C k i with hP
  refine ⟨P, fun i k => hC k i, fun l i => ⟨D i l, hD i l, ?_⟩⟩
  have hx : ∀ x : Fin N → Ω, Rm x = ∑ k, x k • Rm (Pi.single k 1) := by
    intro x
    have : x = ∑ k, x k • (Pi.single k 1 : Fin N → Ω) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp
  have e1 : Rm (Jl (v i)) = ∑ l, (P * Mat Jl v) l i • v l := by
    rw [hx]
    simp only [hCe, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rfl
  have e2 := hDe i
  rw [e1] at e2
  have e3 : ∑ l, ((P * Mat Jl v) l i -
      (1 : Matrix (Fin r) (Fin r) Ω) l i - ϖ * D i l) • v l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, e2, mul_smul, ← Finset.smul_sum]
    simp [Matrix.one_apply, ite_smul]
  have := Fintype.linearIndependent_iff.1 hv _ e3 l
  exact sub_eq_zero.1 this
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
