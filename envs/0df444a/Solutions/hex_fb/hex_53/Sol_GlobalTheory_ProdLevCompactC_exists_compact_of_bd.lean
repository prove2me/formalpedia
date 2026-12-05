-- Prove2me | solution 1 for GlobalTheory.ProdLevCompactC.exists_compact_of_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:44.264865+00:00
-- url     : https://prove2.me/submissions/0249a65f-f8b3-430b-8e01-0fc59da95203

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_9b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactEntriesBd
import Theorems.hex_41.hex_06.Thm_GlobalTheory_ProdLevCompactC_exists_compact_entries_bd
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_84.hex_45.Thm_GlobalTheory_Member_infiniteAdele_bijective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cf.hex_17.Thm_GlobalTheory_StabCompact_det_gram_ne_zero
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_StabCompact_exists_compact_adele
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory.StdFrames (cpt sg OA mem_OA_iff)
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.ProdLevCompactC
variable {D : D7}
namespace GlobalTheory.ProdLevCompactC
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (N : ℕ) (hN : N ≠ 0) :
    ∃ C : Set (GA D V), IsCompact C ∧ ∀ k ∈ GfC V,
      (∀ i j, (N : Lev.EAf D) * (β⁻¹ * Lev.finE V k * β).val i j ∈ OA D) → k ∈ C := by
  obtain ⟨θ₀, hθ₀⟩ := (GlobalTheory.Member.infiniteAdele_bijective D).1
  let θ : D.what₂.Tau → (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) := fun ρ => θ₀ (tauE D ρ)
  have hθ : IsInfFam θ := fun ρ => hθ₀ _
  obtain ⟨C, hC, hCe⟩ := exists_compact_entries_bd β N hN
  obtain ⟨C', hC', hCe'⟩ := GlobalTheory.StabCompact.exists_compact_adele D θ hθ 1 C hC
  have := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField D.host.F
  have : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  obtain ⟨K, hK, hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF D.host.F) D.sp.cm.sig V.gram
    (GlobalTheory.StabCompact.det_gram_ne_zero V) C' hC'
  refine ⟨K, hK, fun k h2 h1 => hKe k fun i j => hCe' _ (hCe (finHom V k) h1 i j) fun ρ => ?_⟩
  have hU : infMat D.sp.cm.sig V.gram (θ ρ) k ∈ Matrix.unitaryGroup (Fin V.rank) ℂ := by
    have h3 : (infHom V k).1 = 1 := congrArg Units.val (show infHom V k = 1 from h2)
    have h4 : infMat D.sp.cm.sig V.gram (θ ρ) k = ((infHom V k).1).map (θ ρ) := rfl
    rw [h4, h3, Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _
  exact _root_.entry_norm_bound_of_unitary hU i j
end GlobalTheory.ProdLevCompactC
