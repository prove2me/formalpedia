-- Prove2me | solution 1 for GlobalTheory.HolDict.TransvGroup.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:09.505699+00:00
-- url     : https://prove2.me/submissions/890f621a-ed29-48bb-912f-0feb01b59820

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_c4.hex_62.Thm_GlobalTheory_HolDict_TransvGroup_par_tvHom
import Theorems.hex_04.hex_80.Thm_GlobalTheory_HolDict_TransvGroup_tvHom_mem_iff
import Theorems.hex_76.hex_40.Thm_GlobalTheory_HolDict_TransvGroup_continuous_par
import Theorems.hex_a2.hex_6d.Thm_GlobalTheory_HolDict_TransvGroup_continuous_tvHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J N : Matrix (Fin n) (Fin n) E} {δ : E}
variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite F E]
namespace GlobalTheory.HolDict.TransvGroup
theorem _root_.solution [T2Space (HA R σ J)] (hN : N * N = 0) (hJ : Formalism.UG.cT (σ : E →+* E) N * J = J * N) (hδ : σ δ = -δ)
    (h0 : δ ≠ 0) {i j : Fin n} (hij : N i j ≠ 0) (Z : Subgroup (HA R σ J))
    (hmem : ∀ z : HA R σ J, z ∈ Z ↔ ∃ s, tvHom R σ hN hJ hδ s = z) :
    (∃ e : Multiplicative R ≃ₜ* Z, ∀ a, ((e a : Z) : HA R σ J) ∈ HFinIn R σ J ↔
      Multiplicative.toAdd a ∈ Set.range (algebraMap F R)) ∧ IsClosed (Z : Set (HA R σ J)) := by
  obtain ⟨c, hc⟩ := Module.Projective.exists_dual_eq_one F h0
  have hl := par_tvHom R σ hN hJ hδ hc hij
  have c1 := continuous_par (J := J) R σ c (N i j)⁻¹ i j
  have c2 := continuous_tvHom R σ hN hJ hδ
  refine ⟨⟨⟨⟨⟨fun s => ⟨tvHom R σ hN hJ hδ s, (hmem _).2 ⟨s, rfl⟩⟩,
      fun z => par R σ c (N i j)⁻¹ i j z.1, hl, fun z => ?_⟩,
      fun s t => Subtype.ext ((tvHom R σ hN hJ hδ).map_mul s t)⟩, c2.subtype_mk _, c1.comp continuous_subtype_val⟩,
      tvHom_mem_iff R σ hN hJ hδ hc hij⟩, ?_⟩
  · obtain ⟨z, hz⟩ := z
    obtain ⟨s, rfl⟩ := (hmem _).1 hz
    exact Subtype.ext (congrArg (tvHom R σ hN hJ hδ) (hl s))
  · have := Function.LeftInverse.isClosed_range (X := HA R σ J) hl c1 c2
    have e : (Z : Set (HA R σ J)) = Set.range (tvHom R σ hN hJ hδ : Multiplicative R → HA R σ J) := Set.ext hmem
    rw [e]
    exact this
end GlobalTheory.HolDict.TransvGroup
