-- Prove2me | solution 2 for GlobalTheory.TateChiQ.estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:35.782511+00:00
-- url     : https://prove2.me/submissions/245d462e-f8cf-4e90-8696-0a44750f505a

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateNoTwistedInvariantsComplexPadic
import Theorems.hex_34.hex_06.Thm_GlobalTheory_TateChiQ_zeta_pow
import Theorems.hex_9c.hex_ee.Thm_GlobalTheory_TateChiQ_zeta_prim
import Theorems.hex_ca.hex_fe.Thm_GlobalTheory_TateChiQ_Fz_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_e1.Thm_GlobalTheory_MemLoc_FitsEx_zeta_prim
import Theorems.hex_5f.hex_ad.Thm_GlobalTheory_MemLoc_TateTwist_Fz_mono
import Theorems.hex_55.hex_47.Thm_GlobalTheory_MemLoc_TateTwist_Vz_stable
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_b3.hex_1d.Thm_GlobalTheory_MemLoc_TateTwist_le_natDegree
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_MemLoc_TateTwist_pow_mem_Fz
import Theorems.hex_af.hex_24.Thm_GlobalTheory_MemLoc_TateTwist_zeta_pow
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemLoc_TateTwist_zeta_prim
import Theorems.hex_c3.hex_1d.Thm_P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TateChiQ
open GlobalTheory.MemLoc
open GlobalTheory.MemLoc.TateTwist (Fz Vz bound decomp Vz_stable le_natDegree pow_mem_Fz σC_algebraMap)
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TateChiQ
theorem _root_.solution (ζ : ℕ → Om l) (χ : GQ l →* ℤ_[l]ˣ) (cZ0 : ζ 0 = 1) (cZs : ∀ m, ζ (m + 1) ^ l = ζ m) (cZ1 : ζ 1 ≠ 1)
    (cχ : ∀ (g : GQ l) (m : ℕ) (x : Om l), x ^ (l ^ m) = 1 → g x = x ^ (PadicInt.toZModPow m (χ g : ℤ_[l])).val) (n : ℕ) (hn : 1 ≤ n) (g : GQ l) (hg : g ∈ (Fz (ζ n)).fixingSubgroup)
    (c : ℚ_[l]) (y₀ y : Om l) (h₀ : y₀ ∈ Fz (ζ n)) (hy : y ∈ ⨆ k, Fz (ζ k)) :
    ∃ b : Om l, ‖(l : Om l)‖ * ‖b - y₀‖ ≤ ‖y - y₀‖ ∧
      ‖(l : Om l)‖ * (‖c - 1‖ * ‖b‖) ≤ ‖g y * algebraMap _ _ c - y‖ := by
  have hy' : y ∈ ((⨆ k, Fz (ζ k) : IntermediateField _ _) : Set (Om l)) := hy
  rw [IntermediateField.coe_iSup_of_directed (Fz_mono ζ χ cZ0 cZs cZ1 cχ).directed_le, Set.mem_iUnion] at hy'
  obtain ⟨m, hm⟩ := hy'
  have hm' : y ∈ Fz (ζ (n + m)) := Fz_mono ζ χ cZ0 cZs cZ1 cχ (Nat.le_add_left m n) hm
  rw [← zeta_pow ζ χ cZ0 cZs cZ1 cχ n m] at hg h₀
  obtain ⟨b, hb, w, hw, rfl⟩ := decomp _ (l ^ m) y hm'
  have hz := zeta_prim ζ χ cZ0 cZs cZ1 cχ (n + m)
  refine ⟨b, ?_, ?_⟩
  · have := bound n m _ hn hz (b - y₀) w (sub_mem hb h₀) hw
    rwa [sub_add_eq_add_sub] at this
  · have hc : ∀ d : ℚ_[l], algebraMap _ (Om l) d ∈ Fz (ζ (n + m) ^ l ^ m) := fun d =>
      IntermediateField.algebraMap_mem _ d
    have := bound n m _ hn hz (algebraMap _ _ (c - 1) * b) (algebraMap _ _ c * g w - w)
      (mul_mem (hc _) hb) (sub_mem ((Vz _ _).smul_mem ⟨_, hc c⟩ (Vz_stable n m _ hz g hg w hw)) hw)
    rw [norm_mul, norm_algebraMap'] at this
    convert this using 2
    rw [map_add, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg b hb, map_sub, map_one]
    ring
end GlobalTheory.TateChiQ
