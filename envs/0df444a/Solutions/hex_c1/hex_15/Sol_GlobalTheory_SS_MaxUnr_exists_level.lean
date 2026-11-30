-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:48.920819+00:00
-- url     : https://prove2.me/submissions/69cc5d38-1281-437d-ac68-0fd7a0d40676

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_SS_MaxUnr_pow_pow_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)]
omit [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {q : ℕ} {S : Type*} [CommRing S] [Algebra V S] {x : S}
    (hx : x ∈ Algebra.adjoin V (Teich q S)) :
    ∃ f, 1 ≤ f ∧ ∀ g, x ∈ Algebra.adjoin V {t : S | t ^ q ^ (f * g) = t} := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, h⟩ := hx
    exact ⟨f, hf, fun g => Algebra.subset_adjoin (pow_pow_mul_eq h g)⟩
  | algebraMap v => exact ⟨1, le_rfl, fun g => Subalgebra.algebraMap_mem _ v⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, hx⟩ := hx
    obtain ⟨g, hg, hy⟩ := hy
    refine ⟨f * g, Nat.mul_pos hf hg, fun k => add_mem ?_ ?_⟩
    · rw [mul_assoc]; exact hx _
    · rw [mul_comm f g, mul_assoc]; exact hy _
  | mul x y _ _ hx hy =>
    obtain ⟨f, hf, hx⟩ := hx
    obtain ⟨g, hg, hy⟩ := hy
    refine ⟨f * g, Nat.mul_pos hf hg, fun k => mul_mem ?_ ?_⟩
    · rw [mul_assoc]; exact hx _
    · rw [mul_comm f g, mul_assoc]; exact hy _
end GlobalTheory.SS.MaxUnr
