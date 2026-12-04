-- Prove2me | solution 1 for GlobalTheory.TopSteps.CrysRules.multV_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:09.409855+00:00
-- url     : https://prove2.me/submissions/63bb88a4-dca2-4f11-b943-8423c3622316

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_3c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDual
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Definitions.hex_17.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfWachMonoidal
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorBcrisToBdR
import Definitions.hex_e9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLeStatement
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_ce.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZeroStatement
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Theorems.hex_c9.hex_12.Thm_GlobalTheory_TopSteps_CrysRules_isDR
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_84.hex_98.Thm_GlobalTheory_T_deRham_comparison_isFiltered
import Theorems.hex_d2.hex_ec.Thm_GlobalTheory_TwistJump_finrank_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CrysRules
open GlobalTheory.AdmLoc Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct Module
open GlobalTheory.TwistJump GlobalTheory.Cmp.JumpDict GlobalTheory.Cmp.SmallJumps
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (K LL : FinExt l)
include T
namespace GlobalTheory.TopSteps.CrysRules
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V]
    (ρ ρ' : Representation ↥LL.1 ↥(GK K) V) (θ : ↥(GK K) →* (↥LL.1)ˣ)
    (hρ : ∀ g x, ρ' g x = (θ g : ↥LL.1) • ρ g x) (hθ : IsCrys (P.PD K) (charRep θ))
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (b : ℤ)
    (h : ∀ a, multV (P.PD K) (charRep θ) τ a = (({b} : Multiset ℤ).count a : ℤ)) (a : ℤ) :
    multV (P.PD K) ρ' τ (a + b) = multV (P.PD K) ρ τ a := by
  haveI := (P.PD K).finK
  obtain ⟨m, k, β, d, hd, h1⟩ := GlobalTheory.T.deRham_comparison_isFiltered l P AI T K LL ↥LL.1 (charRep θ) (isDR T K LL _ hθ) 0 1
    ⟨1 ⊗ₜ ⟨1, (P.PD K).one_mem⟩, rfl⟩
  have key := finrank_twist (P.PD K) (AlgHom.id ↥LL.1 ↥LL.1) ρ ρ' (charRep θ) (fun g => (θ g : ↥LL.1))
    (fun _ _ => rfl) hρ k β d hd h1 τ b (fun a => by
      rw [h, Multiset.count_singleton]; split_ifs <;> rfl)
  rw [multV, multV, add_right_comm, key, key]
end GlobalTheory.TopSteps.CrysRules
