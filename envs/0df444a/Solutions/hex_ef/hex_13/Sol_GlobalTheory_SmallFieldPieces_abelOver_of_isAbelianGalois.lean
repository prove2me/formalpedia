-- Prove2me | solution 1 for GlobalTheory.SmallFieldPieces.abelOver_of_isAbelianGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:05.736017+00:00
-- url     : https://prove2.me/submissions/81e5cd4c-2457-41a1-8c50-179f6fe79a1a

import Mathlib
import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfIsAlgebraic
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRayFieldInRestrictScalars
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_21.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardFilterLeLogClassNumber
import Definitions.hex_0e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeDvdOfMemDifferent
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_14.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmallFieldClassFieldPieces
import Theorems.hex_c4.hex_c0.Thm_GlobalTheory_HilbertInClosure_isAbelianGalois_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_HilbertInClosure_map_mem_of_normal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.SmallFieldPieces
namespace GlobalTheory.SmallFieldPieces
theorem _root_.solution {E : Type} [Field E] [NumberField E] (j : E →ₐ[ℚ] Qb) (L : Fld)
    (h : j.fieldRange ≤ L) (hab : letI := algThrough j L h; IsAbelianGalois E L) : AbelOver j.fieldRange L := by
  have hm : ∀ σ : Qb ≃ₐ[ℚ] Qb, (∀ x ∈ j.fieldRange, σ x = x) → σ ∈ GalOf j.fieldRange := fun σ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2
  refine ⟨h, fun σ hσ => map_mem_of_normal j L h ?_ σ (hm σ hσ),
    fun σ τ hσ hτ => (isAbelianGalois_iff j L h).1 hab σ (hm σ hσ) τ (hm τ hτ)⟩
  let := algThrough j L h
  infer_instance
end GlobalTheory.SmallFieldPieces
