-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:15.215595+00:00
-- url     : https://prove2.me/submissions/4d4d9aff-64c0-4956-8c9b-97ff1bffa9db

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_c1.hex_ab.Thm_GlobalTheory_HWL_FixedBasis_exists_normal
import Theorems.hex_b4.hex_5f.Thm_GlobalTheory_HWL_FixedBasis_GK_mem_nhds
import Theorems.hex_4c.hex_28.Thm_GlobalTheory_HWL_FixedBasis_finiteIndex_GK
import Theorems.hex_c2.hex_81.Thm_GlobalTheory_HWL_FixedBasis_base
import Theorems.hex_89.hex_c7.Thm_GlobalTheory_HWL_FixedBasis_lattice
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), FaithH AI →
    ∀ (K LL : FinExt l) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)),
    ∃ e : Module.Basis (Fin (Module.finrank ↥(OL LL) ↥T.L.T)) (RW LL) (TW (RW LL) T),
      FixBasis AI T e := by
  intro l _ P AI hF K LL T
  have := LL.2
  have hc : ∀ c : ℤ_[l], algebraMap ↥(OL LL) ↥LL.1 (algebraMap ℤ_[l] ↥(OL LL) c) =
      algebraMap ℚ_[l] ↥LL.1 (algebraMap ℤ_[l] ℚ_[l] c) := fun c =>
    (IsScalarTower.algebraMap_apply ℤ_[l] ↥(OL LL) ↥LL.1 c).symm.trans
      (IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL.1 c)
  haveI := Module.Free.of_basis (GlobalTheory.Decompl.basisO LL)
  haveI := Module.Finite.of_basis (GlobalTheory.Decompl.basisO LL)
  let H : Subgroup ↥(GK K) := (P.χQ.comp (GK K).subtype).ker
  let f : ↥H →* GQ l := (GK K).subtype.comp H.subtype
  obtain ⟨e, he⟩ := lattice hc T (TensorWitt.main l LL).1 H (AI.actWCbHom.comp f)
    {N | ∃ L : FinExt l, (GK L).Normal ∧ GK L ≤ GK K ∧ N = (GK L).comap f}
    (by rintro _ ⟨L, hL, -, rfl⟩; infer_instance)
    (by
      rintro _ ⟨L, -, hL, rfl⟩ _ ⟨L', -, -, rfl⟩
      obtain ⟨E, h1, h2⟩ := exists_normal (Filter.inter_mem (GK_mem_nhds L) (GK_mem_nhds L'))
      exact ⟨_, ⟨E, h1, fun g hg => hL (h2 hg).1, rfl⟩, fun g hg => (h2 hg).1,
        fun g hg => (h2 hg).2⟩)
    (by
      rintro _ ⟨L, -, -, rfl⟩
      haveI := finiteIndex_GK L
      exact (inferInstance : Finite (↥H ⧸ ((GK L).subgroupOf (GK K)).subgroupOf H)))
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := (mem_nhds_subtype _ _ _).1 hV
      obtain ⟨E, h1, h2⟩ := exists_normal (Filter.inter_mem hU (GK_mem_nhds K))
      exact ⟨_, ⟨E, h1, fun g hg => (h2 hg).2, rfl⟩, fun ν hν => h (h2 hν).1⟩)
    (by
      rintro _ ⟨L, -, hL, rfl⟩ _ μ _ _ B q₀ hB
      exact base AI hF f (fun h => h.2) L (fun g hg hχ => ⟨⟨⟨g, hL hg⟩, hχ⟩, rfl⟩) _
        (fun _ => Iff.rfl) B q₀ hB)
  exact ⟨e, fun g hg i => he ⟨g, hg⟩ i⟩
end GlobalTheory.HWL.FixedBasis
