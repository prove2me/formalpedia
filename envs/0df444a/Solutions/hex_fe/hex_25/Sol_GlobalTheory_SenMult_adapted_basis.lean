-- Prove2me | solution 1 for GlobalTheory.SenMult.adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:57.880797+00:00
-- url     : https://prove2.me/submissions/618cf312-bfe0-4c7f-88f7-fcff335030a5

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_f6.hex_87.Thm_GlobalTheory_Per_Sen_adapted_basis_jumps
import Theorems.hex_60.hex_3b.Thm_GlobalTheory_Per_Sen_finrank_span_image_eq_card
import Theorems.hex_d8.hex_e6.Thm_GlobalTheory_filtration_adapted_basis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
theorem solution (D : Submodule F M) [FiniteDimensional F D] (A : ℤ → Submodule F M) (r : ℕ)
    (hr : Module.finrank F D = r) (hA : Antitone A) (hle : ∀ a, A a ≤ D) (hex : ∀ x ∈ D, ∃ a, x ∈ A a)
    (hsep : ∀ x, (∀ a, x ∈ A a) → x = 0) :
    ∃ (u : Fin r → ℤ) (d : Fin r → M), LinearIndependent F d ∧
      (∀ a, A a = Submodule.span F (d '' {k | a ≤ u k})) ∧
      ∀ a : ℤ, (Module.finrank F (A a) : ℤ) - Module.finrank F (A (a + 1)) =
        ((Finset.univ.filter fun k => a = u k).card : ℤ) := by
  classical
  obtain ⟨m, d, k, hd, hsp⟩ := GlobalTheory.filtration_adapted_basis A hA
    (Submodule.finiteDimensional_of_le (iSup_le hle)) hsep
  have hU : ∀ a : ℤ, (Module.finrank F (A a) : ℤ) - Module.finrank F (A (a + 1)) =
      ((Finset.univ.val.map k).count a : ℤ) := fun a => by
    rw [hsp a, hsp (a + 1), GlobalTheory.Per.Sen.finrank_span_image_eq_card d hd,
      GlobalTheory.Per.Sen.finrank_span_image_eq_card d hd]
    have e : (Finset.univ.filter fun i => a ≤ k i).card
        = (Finset.univ.filter fun i => a + 1 ≤ k i).card + (Finset.univ.filter fun i => a = k i).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      · rw [Finset.disjoint_filter]
        intro i _ h1 h2
        omega
    have e2 : Multiset.count a (Finset.univ.val.map k) = (Finset.univ.filter fun i => a = k i).card := by
      rw [Multiset.count_map]; rfl
    omega
  obtain ⟨u, d', hu, hd', hs⟩ := GlobalTheory.Per.Sen.adapted_basis_jumps D A _ r hr hA hle hex hsep hU
  refine ⟨u, d', hd', hs, fun a => ?_⟩
  rw [hU, ← hu, Multiset.count_map]
  rfl
