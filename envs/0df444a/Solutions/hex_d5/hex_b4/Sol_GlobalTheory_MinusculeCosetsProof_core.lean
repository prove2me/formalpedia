-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:35.664203+00:00
-- url     : https://prove2.me/submissions/1a33f655-5b6d-43fd-82a2-47f0a1d1faba

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_a1.hex_23.Thm_GlobalTheory_MinusculeCosetsProof_le_of_scaleBy_le
import Theorems.hex_96.hex_13.Thm_GlobalTheory_MinusculeCosetsProof_scaleBy_latticeOf
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_MinusculeCosetsProof_exists_of_mem_doubleCosetK
import Theorems.hex_52.hex_68.Thm_GlobalTheory_MinusculeCosetsProof_intLattice_le_std
import Theorems.hex_68.hex_26.Thm_GlobalTheory_MinusculeCosetsProof_scaleBy_std_le_intLattice
import Theorems.hex_25.hex_f2.Thm_GlobalTheory_MinusculeCosetsProof_mk_eq_of_latticeOf_eq
import Theorems.hex_a6.hex_1b.Thm_GlobalTheory_MinusculeCosetsProof_reduction_intLattice
import Theorems.hex_78.hex_9d.Thm_GlobalTheory_MinusculeCosetsProof_le_of_reduction_le
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_MinusculeCosetsProof_isUnit_det_map
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_MinusculeCosetsProof_exists_lift
import Theorems.hex_24.hex_a7.Thm_GlobalTheory_MinusculeCosetsProof_exists_range_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
variable [IsLocalRing O]
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution (hinj : Function.Injective (algebraMap O F)) {ϖ : O}
    (hm : ∀ x ∈ maximalIdeal O, ϖ ∣ x) {a : O} (ha : algebraMap O F a ≠ 0)
    {t : GL (Fin n) F} {D D' : Matrix (Fin n) (Fin n) O}
    (hD : a • (t : Matrix (Fin n) (Fin n) F) = D.map (algebraMap O F))
    (h : D * D' = ϖ • (1 : Matrix (Fin n) (Fin n) O)) :
    (∀ g ∈ doubleCosetK O t, scaleBy O ϖ (stdLattice O F n) ≤ scaleBy O a (latticeOf O g) ∧
      scaleBy O a (latticeOf O g) ≤ stdLattice O F n) ∧
    Set.BijOn (fun c => reduction O (scaleBy O a (latticeOfCoset O c))) (cosetsIn O t)
      {U : Submodule (ResidueField O) (Fin n → ResidueField O) |
        Module.finrank (ResidueField O) U = (D.map (residue O)).rank} := by
  have h1 : ∀ g ∈ doubleCosetK O t,
      scaleBy O ϖ (stdLattice O F n) ≤ scaleBy O a (latticeOf O g) ∧
      scaleBy O a (latticeOf O g) ≤ stdLattice O F n := by
    intro g hg
    obtain ⟨k, hk⟩ := exists_of_mem_doubleCosetK hg
    rw [hk, scaleBy_latticeOf hD]
    exact ⟨scaleBy_std_le_intLattice h k, intLattice_le_std _⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, hk⟩ := exists_of_mem_doubleCosetK hg
    simp only [Set.mem_setOf_eq, latticeOfCoset_mk]
    rw [hk, scaleBy_latticeOf hD, reduction_intLattice hinj, Matrix.map_mul]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map k)
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ e
    simp only [latticeOfCoset_mk] at e
    apply mk_eq_of_latticeOf_eq hinj
    exact le_antisymm
      (le_of_scaleBy_le ha (le_of_reduction_le hm (h1 g hg).2 (h1 g' hg').1 e.le))
      (le_of_scaleBy_le ha (le_of_reduction_le hm (h1 g' hg').2 (h1 g hg).1 e.ge))
  · intro U hU
    obtain ⟨M, hM, hMU⟩ := exists_range_eq _ U hU
    obtain ⟨k, rfl⟩ := exists_lift M hM
    refine ⟨QuotientGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap O F) k * t),
      ⟨_, ⟨_, ⟨k, rfl⟩, 1, one_mem _, (mul_one _).symm⟩, rfl⟩, ?_⟩
    simp only [latticeOfCoset_mk]
    rw [scaleBy_latticeOf hD, reduction_intLattice hinj, Matrix.map_mul, hMU]
end GlobalTheory.MinusculeCosetsProof
