-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.rho_torusPow_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:57:40.427157+00:00
-- url     : https://prove2.me/submissions/35dbf0b6-972d-4531-a6b1-8f41c1f0b71b

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_cf.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
import Theorems.hex_cf.hex_71.Thm_GlobalTheory_CompanionTheory_SatakeBound_torusPow_one_mem_minusculeSet
import Theorems.hex_73.hex_e1.Thm_GlobalTheory_CompanionTheory_SatakeBound_inv_mul_mem_integralGL_of_mem
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_59.hex_99.Thm_GroundTheory_Automorphic_Spherical_mul_mem_minusculeSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra PositivityTheory.JacquetShalikaLocal
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
namespace GlobalTheory.CompanionTheory.SatakeBound
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) {v : V}
    (hK : ∀ g ∈ integralGL F n, ρ g v = v) {e : ℂ} (he : e ≠ 0)
    (hT : ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
      (minusculeSet F n n).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v = e • v) :
    ρ (torusPow F n (fun _ => -1)) v = e⁻¹ • v := by
  set ϖ := torusPow F n (fun _ => (1 : ℤ)) with hϖ
  set c₀ : GL (Fin n) F ⧸ integralGL F n := QuotientGroup.mk ϖ with hc₀
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (integralGL F n) ϖ
  have hout : c₀.out ∈ minusculeSet F n n := by
    rw [hc₀, hk]
    have := mul_mem_minusculeSet (torusPow_one_mem_minusculeSet (F := F) (n := n))
      (integralGL F n).one_mem k.2
    rwa [one_mul] at this
  have hsum : ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
      (minusculeSet F n n).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v = ρ ϖ v := by
    rw [finsum_eq_single _ c₀ fun c hc => ?_]
    · rw [Set.indicator_of_mem hout, one_smul, hc₀, hk, map_mul, Module.End.mul_apply, hK _ k.2]
    · rw [Set.indicator_of_notMem, zero_smul]
      intro hm
      apply hc
      rw [← QuotientGroup.out_eq' c]
      exact (QuotientGroup.eq.2 (inv_mul_mem_integralGL_of_mem hm)).symm
  have h1 : ρ ϖ v = e • v := hsum.symm.trans hT
  have hinv : torusPow F n (fun _ => (-1 : ℤ)) = ϖ⁻¹ := by
    rw [hϖ, ← torusPow_neg]
    congr 1
  have h2 : ρ ϖ⁻¹ (ρ ϖ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [h1, map_smul] at h2
  rw [hinv]
  calc ρ ϖ⁻¹ v = e⁻¹ • (e • ρ ϖ⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ he, one_smul]
    _ = e⁻¹ • v := by rw [h2]
end GlobalTheory.CompanionTheory.SatakeBound
