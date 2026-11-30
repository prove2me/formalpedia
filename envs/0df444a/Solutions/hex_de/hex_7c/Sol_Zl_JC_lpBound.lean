-- Prove2me | solution 1 for Zl.JC.lpBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:15:03.914068+00:00
-- url     : https://prove2.me/submissions/25ceeb51-f6cb-4b42-ae34-a228b11bbd67

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_7a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NotMemLpOfGrowthStatement
import Definitions.hex_03.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LtOneOfPowerBoundStatement
import Definitions.hex_69.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeOneOfPowerBoundsStatement
import Definitions.hex_3b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantFunctionalOpenStabilizerStatement
import Definitions.hex_73.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfPowTendstoZeroStatement
import Definitions.hex_96.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRepIsSmoothFoundationStatement
import Definitions.hex_58.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotoneStatement
import Definitions.hex_24.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingMemLeviStatement
import Definitions.hex_ba.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCentralElementCommutesLeviStatement
import Definitions.hex_a8.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingCentralUnipotentCongruenceStatement
import Definitions.hex_8e.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivFoundationStatement
import Definitions.hex_e4.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionModStatement
import Definitions.hex_10.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientNontrivialExistsMemStatement
import Definitions.hex_0f.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorCentralBlockScalarStatement
import Definitions.hex_af.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityNeZeroSubquotientStatement
import Definitions.hex_f1.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorIrreducibleNontrivialStatement
import Definitions.hex_72.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCentralLeviFixedSubmoduleStatement
import Definitions.hex_60.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCentralLeviCongruenceStatement
import Definitions.hex_5e.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpCoefficientCenterNormPreservedStatement
import Definitions.hex_dc.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOneStatement
import Definitions.hex_62.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusContractingBlockLtOneStatement
import Definitions.hex_bd.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetMeasurableStatement
import Definitions.hex_b7.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBoundStatement
import Definitions.hex_33.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Development
import Theorems.hex_58.hex_34.Thm_Zl_JC_claim
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_91.Thm_GlobalTheory_SmGL_val_deltaHalf
import Theorems.hex_76.hex_53.Thm_GlobalTheory_T_contracting_double_coset_measurable
import Theorems.hex_32.hex_17.Thm_GlobalTheory_T_contracting_double_coset_volume_bound
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_T_invariant_functional_open_stabilizer
import Theorems.hex_60.hex_5a.Thm_GlobalTheory_T_not_mem_Lp_of_growth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult MeasureTheory
open Zl Zl.JC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace Zl.JC
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (hs : IsSmooth π) (hi : π.IsIrreducible) {h : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N)
    (hpos : ∀ a, 0 < (x a).1) (hjm : Zc.jm x hd π ≠ 0) (t : kˣ) (hv : ValuativeRel.valuation k (t : k) < 1)
    (c : Fin h → ℂ) (hc : ∀ i, Zl.ScalarBy (x i) t (c i)) (j : Fin h) (hj : j.val + 1 < h) (p : ℝ) (hp : 0 < p)
    (hL : CoeffLp p π) :
    (modulus k (fun a => Fin ((x a).1)) (zj (fun a => (x a).1) t j))⁻¹ *
      (Real.sqrt (modulus k (fun a => Fin ((x a).1)) (zj (fun a => (x a).1) t j)) *
        ‖∏ i ∈ Finset.univ.filter (· ≤ j), c i‖) ^ p < 1 := by
  classical
  obtain ⟨m, hm, w, l, hw, hl, hcoef⟩ := claim π hs hi x hd hjm t hv c hc j
  borelize (AdGL k N)
  have hopen : IsOpen {g : GL (Fin N) k | l ∘ₗ π g = l} :=
    GlobalTheory.T.invariant_functional_open_stabilizer π (GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k N m)
      (GroundTheory.Automorphic.GLnLocal.isOpen_congruenceSubgroup k N m) l hl
  obtain ⟨F, hF, hFmem⟩ := hL (Measure.haar (G := AdGL k N)) inferInstance w l hopen
  obtain ⟨hmeas, hdisj⟩ := GlobalTheory.T.contracting_double_coset_measurable k h N (fun a => (x a).1) hd hpos t hv j hj m hm
  obtain ⟨c0, hc0, hvol⟩ := GlobalTheory.T.contracting_double_coset_volume_bound k h N (fun a => (x a).1) hd hpos t hv j hj m hm
    (Measure.haar (G := AdGL k N)) inferInstance
  set δ : ℂ := ((deltaHalf k (fun a => Fin ((x a).1)) (zj (fun a => (x a).1) t j) : ℂˣ) : ℂ) with hδdef
  set Λ : ℂ := ∏ i ∈ Finset.univ.filter (· ≤ j), c i
  have hnorm : ‖δ * Λ‖ = Real.sqrt (modulus k (fun a => Fin ((x a).1)) (zj (fun a => (x a).1) t j)) * ‖Λ‖ := by
    rw [norm_mul, hδdef, val_deltaHalf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hnorm]
  refine GlobalTheory.T.not_mem_Lp_of_growth (Measure.haar (G := AdGL k N)) F p hp hFmem _ hmeas hdisj c0 _ 1 ‖δ * Λ‖ hc0 one_pos
    (norm_nonneg _) hvol ?_
  rintro r _ ⟨g, ⟨x1, hx1, y1, hy1, rfl⟩, rfl⟩
  rw [hF, one_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hw y1 hy1]
  have h1 : l (π x1 (π ((leviEmb k (stdBlocks (fun a => (x a).1) hd) (zj (fun a => (x a).1) t j)) ^ r) w)) =
      l (π ((leviEmb k (stdBlocks (fun a => (x a).1) hd) (zj (fun a => (x a).1) t j)) ^ r) w) :=
    LinearMap.congr_fun (hl x1 hx1) _
  rw [h1, hcoef r, norm_pow]
  exact le_of_eq (abs_of_nonneg (by positivity)).symm
end Zl.JC
