-- Prove2me | solution 1 for GlobalTheory.SplitTransvection.exists_invariant_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:56:02.219509+00:00
-- url     : https://prove2.me/submissions/2bc6cf10-18cc-4be9-b008-cfeaea257fb8

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionalsStatement
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_5c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceTransvectionActsPositivelyInvariantFor
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.SplitTransvection
namespace GlobalTheory.SplitTransvection
theorem _root_.solution {L V : Type} [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [CompactSpace L] [AddCommGroup V] (γ : L → V) (U : Set L) (hU : U ∈ nhds (0 : L))
    (hγ : ∀ u ∈ U, ∀ a, γ (a + u) = γ a) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (σ : ι → L), ∀ b, ∑ i, γ (b + σ i) = ∑ i, γ (σ i) := by
  let H : AddSubgroup L :=
    { carrier := {u | ∀ a, γ (a + u) = γ a}
      zero_mem' := fun a => by rw [add_zero]
      add_mem' := fun {u w} hu hw a => by rw [← add_assoc, hw, hu]
      neg_mem' := fun {u} hu a => by rw [← hu (a + -u), neg_add_cancel_right] }
  have hH : IsOpen (H : Set L) := H.isOpen_of_mem_nhds (Filter.mem_of_superset hU hγ)
  haveI : Finite (L ⧸ H) := H.quotient_finite_of_isOpen hH
  letI : Fintype (L ⧸ H) := Fintype.ofFinite _
  refine ⟨L ⧸ H, inferInstance, inferInstance, Quotient.out, fun b => ?_⟩
  refine Fintype.sum_equiv (Equiv.addLeft (b : L ⧸ H)) _ _ fun q => ?_
  have h : -(b + q.out) + ((b : L ⧸ H) + q).out ∈ H := by
    rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq', QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
  have := h (b + q.out)
  rw [add_neg_cancel_left] at this
  exact this.symm
end GlobalTheory.SplitTransvection
