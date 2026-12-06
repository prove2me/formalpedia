-- Prove2me | solution 1 for GlobalTheory.TateChiQ.exists_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:57:22.402947+00:00
-- url     : https://prove2.me/submissions/7655b47d-b3d0-4e57-a775-fe73c01e845e

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateNoTwistedInvariantsComplexPadic
import Theorems.hex_b3.hex_1d.Thm_GlobalTheory_MemLoc_TateTwist_le_natDegree
import Theorems.hex_34.hex_06.Thm_GlobalTheory_TateChiQ_zeta_pow
import Theorems.hex_9c.hex_ee.Thm_GlobalTheory_TateChiQ_zeta_prim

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
theorem solution (ζ : ℕ → Om l) (χ : GQ l →* ℤ_[l]ˣ) (cZ0 : ζ 0 = 1) (cZs : ∀ m, ζ (m + 1) ^ l = ζ m) (cZ1 : ζ 1 ≠ 1)
    (cχ : ∀ (g : GQ l) (m : ℕ) (x : Om l), x ^ (l ^ m) = 1 → g x = x ^ (PadicInt.toZModPow m (χ g : ℤ_[l])).val) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j ≠ 0) :
    ∃ g ∈ (Fz (ζ n)).fixingSubgroup, (χ g : ℤ_[l]) ^ j ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := le_natDegree n j _ hn (zeta_prim ζ χ cZ0 cZs cZ1 cχ (n + j))
  rw [zeta_pow ζ χ cZ0 cZs cZ1 cχ] at h1
  set z := ζ (n + j) with hz
  set F := Fz (ζ n)
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hsep : (minpoly F z).Separable := (minpoly.irreducible hint).separable
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Om l) hsep (IsAlgClosed.splits _)] at h1
  have h2 : (minpoly F z).rootSet (Om l) ⊆
      ((Polynomial.nthRoots j (1 : ℤ_[l])).toFinset.image
        fun t => z ^ (PadicInt.toZModPow (n + j) t).val : Finset (Om l)) := by
    intro r hr
    obtain ⟨s, hs⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic (Polynomial.aeval_eq_zero_of_mem_rootSet hr)
    have hg : s.restrictScalars ℚ_[l] ∈ F.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => s.commutes ⟨x, hx⟩
    rw [Finset.coe_image]
    refine ⟨χ (s.restrictScalars ℚ_[l]), ?_, ?_⟩
    · simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hj)] using hcon _ hg
    · exact (cχ _ _ _ (zeta_prim ζ χ cZ0 cZs cZ1 cχ (n + j)).pow_eq_one).symm.trans hs
  have h3 := Set.ncard_le_ncard h2 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h3
  have h4 := h1.trans (h3.trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))))
  exact absurd h4 (not_le.2 (Nat.lt_pow_self (Fact.out : l.Prime).one_lt))
