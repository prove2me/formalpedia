-- Prove2me | solution 1 for UpperTheory.N.LocRes.caseB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:35.679706+00:00
-- url     : https://prove2.me/submissions/db77607b-aa34-4eb0-a7b7-3faf02142b3a

import Mathlib
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_69.hex_cf.Thm_GlobalTheory_Cyc_finrank_Ks
import Theorems.hex_cc.hex_c8.Thm_GlobalTheory_Cyc_mem_GKs_iff_mem_Gj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.LocRes
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.LocRes
theorem _root_.solution (P : LocPrime l) (H : LocHW l P) {K LL : FinExt l} {s : ℕ} (h : Good K s LL) (hK : Ks K s = K.1) :
    LiftingTheory.CaseB (H.W K s LL h) := by
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [GlobalTheory.Cyc.mem_GKs_iff_mem_Gj, H.W_s]
    show (x : GQ l) ∈ (Ks K s).fixingSubgroup
    rw [hK]
    exact x.2
  · have h1 := GlobalTheory.Cyc.finrank_Ks K s h.1
    rw [hK, ← Module.finrank_mul_finrank ℚ_[l] ↥(K0 K) ↥K.1] at h1
    have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
    have : FiniteDimensional ℚ_[l] ↥(K0 K) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toLinearMap
        (IntermediateField.inclusion_injective (inf_le_left : K0 K ≤ K.1))
    rw [P.PD_p, H.W_s]
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1
end UpperTheory.N.LocRes
