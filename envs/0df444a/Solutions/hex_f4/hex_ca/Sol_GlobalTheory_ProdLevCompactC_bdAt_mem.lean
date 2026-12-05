-- Prove2me | solution 1 for GlobalTheory.ProdLevCompactC.bdAt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:36.767477+00:00
-- url     : https://prove2.me/submissions/bd116c19-090f-4832-8399-4d278ae62591

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_9b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactEntriesBd
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_ProdLevCompactC_inBasis_apply
import Theorems.hex_64.hex_7f.Thm_GlobalTheory_ProdLevCompactC_exists_nat_mul_le_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {n : ℕ} (β : GL (Fin n) (Lev.EAf D)) (P : Finset (Pl D.host.E)) {n' : P → ℕ} (h : ∀ w, n' w = n)
    (K : ∀ w : P, Subgroup (GL (Fin (n' w)) (Kw w.1))) (w : P)
    (hK : ∃ C : Set (GL (Fin (n' w)) (Kw w.1)), IsCompact C ∧ (K w : Set (GL (Fin (n' w)) (Kw w.1))) ⊆ C) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ z ∈ GlobalTheory.FunObj.prodLev β P h K, BdAt w.1 N (β⁻¹ * z * β).val := by
  obtain ⟨C, hC, hKC⟩ := hK
  obtain ⟨N, hN, hb⟩ := exists_nat_mul_le_one w.1
    (⋃ p : Fin (n' w) × Fin (n' w), (fun g : GL (Fin (n' w)) (Kw w.1) => g.val p.1 p.2) '' C)
    (isCompact_iUnion fun p => hC.image (Units.continuous_val.matrix_elem p.1 p.2))
  refine ⟨N, hN, fun z hz i j => ?_⟩
  have h1 : GlobalTheory.FunObj.inBasis (h w) β w.1 z ∈ K w := Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hz).1 w
  rw [map_mul, map_natCast, ← inBasis_apply (h w)]
  exact hb _ (Set.mem_iUnion.2 ⟨(finCongr (h w).symm i, finCongr (h w).symm j), _, hKC h1, rfl⟩)
end GlobalTheory.ProdLevCompactC
