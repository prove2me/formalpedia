-- Prove2me | solution 1 for GlobalTheory.NL.CompD.exists_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:14.924608+00:00
-- url     : https://prove2.me/submissions/302dcefc-b118-4a38-abe1-062948d58ac1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_e3.hex_88.Thm_GlobalTheory_NL_CompD_exists_sum
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_NL_CompD_mem_DdRE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_33.Thm_GlobalTheory_DRFil_mem_DdRE
import Theorems.hex_bd.hex_57.Thm_GlobalTheory_DeRhamCompare_mem_DdRE
import Theorems.hex_fc.hex_43.Thm_GlobalTheory_MemLoc_LogEx_exists_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.CompD
theorem _root_.solution [FiniteDimensional Qp K] (hc : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K) (τ : K →ₐ[Qp] LL)
    (N : Submodule LL (T.V ⊗[Qp] BdR)) (hle : N ≤ DdR PD T.ρ)
    (hN : ∀ c : K, ∀ x ∈ N, mu Qp LL T.V (algebraMap K BdR c) x ∈ N)
    (x : T.V ⊗[Qp] BdR) (hx : x ∈ N) :
    ∃ y ∈ N, y ∈ DdRE PD T.ρ τ ∧ x - y ∈ others PD T τ := by
  classical
  obtain ⟨y, h1, h2⟩ := exists_sum hc N hN x hx
  have h3 : ∀ σ, y σ ∈ DdRE PD T.ρ σ := fun σ => (mem_DdRE PD T σ _).2 ⟨hle (h2 σ).1, (h2 σ).2⟩
  refine ⟨y τ, (h2 τ).1, h3 τ, ?_⟩
  rw [← h1, ← Finset.sum_erase_eq_sub (Finset.mem_univ τ)]
  exact Submodule.sum_mem _ fun σ hσ => Submodule.mem_iSup_of_mem σ
    (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hσ) (h3 σ))
end GlobalTheory.NL.CompD
