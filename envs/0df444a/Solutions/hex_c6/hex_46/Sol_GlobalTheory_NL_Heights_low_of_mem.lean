-- Prove2me | solution 1 for GlobalTheory.NL.Heights.low_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:57.90874+00:00
-- url     : https://prove2.me/submissions/230dd177-19e9-48ca-949f-0d69b4375a0f

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Definitions.hex_41.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSum
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_bd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevel
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Theorems.hex_1e.hex_80.Thm_GlobalTheory_NL_Heights_const_on
import Theorems.hex_b0.hex_84.Thm_GlobalTheory_NL_Heights_single_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Heights
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
namespace GlobalTheory.NL.Heights
theorem _root_.solution {M' : Type} [AddCommGroup M'] [Module L M'] (ι : M →ₗ[L] M') (D : Submodule L M)
    (Fl : ℤ → Submodule L M') (Λ : Submodule L (ℤ → M))
    (hΛ : ∀ f, f ∈ Λ ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k, f k ∈ D ∧ ι (f k) ∈ Fl (-k))
    (hB : ∃ m : ℤ, ∀ f ∈ Λ, ∀ k < m, f k = 0) (η : ℕ) (hη : ∀ a, (η : ℤ) < a → Fl (a + 1) = Fl a)
    (f : ℤ → M) (hf : f ∈ Λ) (k : ℤ) (hk : k < -(η : ℤ)) : f k = 0 := by
  obtain ⟨m, hm⟩ := hB
  obtain ⟨h1, h2⟩ := ((hΛ f).1 hf).2 k
  have h3 : (Pi.single (min (m - 1) k) (f k) : ℤ → M) ∈ Λ := by
    refine (hΛ _).2 ⟨⟨min (m - 1) k, fun j hj => Pi.single_eq_of_ne hj.ne _⟩, fun j => ⟨single_mem h1 _ _, ?_⟩⟩
    by_cases hj : j = min (m - 1) k
    · rw [hj, Pi.single_eq_same,
        const_on Fl (-k) (-(min (m - 1) k)) (by omega) fun c h4 _ => hη c (by omega)]
      exact h2
    · rw [Pi.single_eq_of_ne hj, map_zero]
      exact Submodule.zero_mem _
  have h4 := hm _ h3 (min (m - 1) k) (by omega)
  rwa [Pi.single_eq_same] at h4
end GlobalTheory.NL.Heights
