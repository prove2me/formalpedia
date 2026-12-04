-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_restrict_nonneg_of_isEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:13:33.705291+00:00
-- url     : https://prove2.me/submissions/a47aef22-4015-483d-8040-f39e41a2ea3b

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_82.hex_1c.Thm_GroundTheory_PAdicHodge_Robba_ord_nonneg_iff
import Theorems.hex_be.hex_4e.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_le_one_of_smul_eq
import Theorems.hex_ac.hex_12.Thm_GroundTheory_PAdicHodge_PhiModule_det_mem_of_forall_mem
import Theorems.hex_ba.hex_03.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isUnit_det
import Theorems.hex_af.hex_e4.Thm_GroundTheory_PAdicHodge_PhiModule_mul_map_eq_mul_phiMatrix
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_restrict
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_9f.hex_b8.Thm_GroundTheory_PAdicHodge_compound_mulVec_map_maxMinor_of_mul_eq
import Theorems.hex_14.hex_80.Thm_GroundTheory_PAdicHodge_maxMinor_ne_zero_iff_linearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (hψ : Robba.IsGaussScaling ψ Q) (hQ : 0 < Q)
    (hψn : ∀ u : (Robba K)ˣ, Robba.norm1 (ψ u) = Robba.norm1 (u : Robba K))
    {Ψ : M →ₛₗ[ψ] M} (hΨ : IsEtale Ψ) {N : Submodule (Robba K) M} (h : IsStable Ψ N)
    [Module.IsTorsionFree (Robba K) (M ⧸ N)] [Module.Free (Robba K) N] [Module.Finite (Robba K) N] :
    0 ≤ deg (Robba.unitOrd ψ hψn) (restrict Ψ N h) := by
  classical
  obtain ⟨b, hb⟩ := hΨ
  have hNphi := isPhiModule_restrict ((isPhiModule_iff_isUnit_det b Ψ).2 (IsEtale.isUnit_det hb)) h
  set k := finrank (Robba K) N
  let bN : Basis (Fin k) (Robba K) N := Module.finBasisOfFinrankEq _ _ rfl
  set Y : Matrix (Fin (finrank (Robba K) M)) (Fin k) (Robba K) :=
    Matrix.of fun i j => b.repr (bN j : M) i
  set C := phiMatrix bN (restrict Ψ N h)
  have hrel := mul_map_eq_mul_phiMatrix b h bN
  have hx : maxMinor Y ≠ 0 := by
    rw [maxMinor_ne_zero_iff_linearIndependent]
    have hli := bN.linearIndependent.map' (b.equivFun.toLinearMap ∘ₗ N.subtype)
      (by rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_subtype])
    have hcol : Y.col = (b.equivFun.toLinearMap ∘ₗ N.subtype) ∘ bN := by
      funext j i
      simp [Y, Matrix.col, Basis.equivFun_apply]
    rw [hcol]
    exact hli
  have hC := (isPhiModule_iff_isUnit_det bN _).1 hNphi
  have key := compound_mulVec_map_maxMinor_of_mul_eq ψ (phiMatrix b Ψ) Y C hrel
  have hle := Robba.gaussNorm_le_one_of_smul_eq hψ hQ hx (B := compound k (phiMatrix b Ψ))
    (fun s t => det_mem_of_forall_mem _ _ fun i j => hb.1 _ _)
    (Robba.unit_mem_bounded hC.unit) (fun s => by
      have := congrFun key s
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [IsUnit.unit_spec, ← this])
  rw [deg_eq _ bN _ hNphi, degIn]
  exact (Robba.ord_nonneg_iff _).2 hle
end GroundTheory.PAdicHodge.PhiModule
