-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:42:45.329934+00:00
-- url     : https://prove2.me/submissions/235f6714-641e-4d7b-a967-7f2a9926979e

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CyclicCMExtension PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
theorem _root_.solution (L : IntermediateField E Ω) [FiniteDimensional E L] :
    ∃ y : Ω, ∀ σ : G E Ω, σ y = y → σ ∈ L.fixingSubgroup := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E L
  refine ⟨α, fun σ hσ ↦ ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hmem : (⟨x, hx⟩ : L) ∈ Algebra.adjoin E {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), hα]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hmem
  obtain ⟨f, hf⟩ := hmem
  have hx' : x = Polynomial.aeval (α : Ω) f := by
    have h1 : ((Polynomial.aeval α f : L) : Ω) = x := by rw [hf]
    rw [← h1]
    exact (Polynomial.aeval_algHom_apply L.val α f).symm
  rw [hx']
  conv_rhs => rw [← hσ]
  exact (Polynomial.aeval_algHom_apply (σ : Ω →ₐ[E] Ω) (α : Ω) f).symm
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
