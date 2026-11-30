-- Prove2me | solution 1 for GlobalTheory.RedFun.IsRed.push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:19:00.576741+00:00
-- url     : https://prove2.me/submissions/3c871cb0-ff0c-4d0c-a9a8-a42a6d0ae6b2

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Theorems.hex_75.hex_1c.Thm_GlobalTheory_RedFun_map_surj
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_24.hex_bc.Thm_GlobalTheory_RedFun_J_map
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_RedFun_J_smulO
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_T_kernel_inverse_fibreProduct_lattices
import Theorems.hex_60.hex_34.Thm_P2M_GlobalTheory_RedFun_sum_mem_D__fd084c81834f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
variable {E ρ}
namespace GlobalTheory.RedFun
namespace IsRed
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] {lam : O} {κ : k⸨X⸩ →+* Rk}
    (h : IsRed E ρ (k := k) lam κ) (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (hc : ((W.DelF.card : ℕ) : k) ≠ 0) {T T' : LocLat G Qp LL O} {A A' : Ob k G}
    {q : ↥T.L.T →ₗ[O] (Fin A.m → k)} {q' : ↥T'.L.T →ₗ[O] (Fin A'.m → k)}
    {g : (Fin A.m → k) →ₗ[k] (Fin A'.m → k)} (hq : Onto T A q) (hq' : Onto T' A' q') (hg : IsHom A A' g)
    (x : ↥(DΔ W T)) : ∃ x' : ↥(DΔ W T'), J E ρ T' q' x' = g.baseChange Rk (J E ρ T q x) := by
  obtain ⟨T'', f, f', h1, h2⟩ := (GlobalTheory.T.kernel_inverse_fibreProduct_lattices lam h.lam_ne ((h.res_ker lam).2 dvd_rfl)).2.2 T A q T' A' q' g hq hq' hg
  obtain ⟨z, hz⟩ := map_surj hm f h1 x
  obtain ⟨u, hu⟩ := h.res_surj ((W.DelF.card : ℕ) : k)⁻¹
  set z' := ∑ δ ∈ W.DelF, W.γD T'' δ z with hz'
  have hzΔ : z' ∈ DΔ W T'' := sum_mem_DΔ T'' z
  have h3 : W.map f z' = W.DelF.card • (x : W.DD T) := by
    rw [hz', map_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun δ hδ => (W.map_γ f δ z).trans (by rw [hz]; exact x.2 δ hδ)
  refine ⟨⟨u • W.map f' z', fun δ hδ => by rw [map_smul, ← W.map_γ, hzΔ δ hδ]⟩, ?_⟩
  have h4 : J E ρ T' q' (W.map f' z') = g.baseChange Rk (J E ρ T q (W.map f z')) := by
    rw [J_map E ρ f (q ∘ₗ EtaleExact.latMap f) q LinearMap.id
        (fun y y' e => congrArg q (Subtype.ext e)),
      J_map E ρ f' (q ∘ₗ EtaleExact.latMap f) q' g
        (fun y y' e => (congrArg q' (Subtype.ext e)).trans (h2 y)), LinearMap.baseChange_id]
    rfl
  change J E ρ T' q' (u • W.map f' z') = _
  rw [J_smulO, h4, h3, map_nsmul, map_nsmul, hu, algebraMap_smul, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hc]
end IsRed
end GlobalTheory.RedFun
