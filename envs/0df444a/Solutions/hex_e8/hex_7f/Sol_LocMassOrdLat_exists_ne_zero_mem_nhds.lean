-- Prove2me | solution 1 for LocMassOrdLat.exists_ne_zero_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:13.006769+00:00
-- url     : https://prove2.me/submissions/91aa475f-d2b6-4033-aef2-5061d70d39b4

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdLat
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter
open scoped TensorProduct
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace LocMassOrdLat
theorem _root_.solution {U : Set (Fv F v)} (hU : U ∈ 𝓝 (0 : Fv F v)) :
    ∃ t ∈ U, t ≠ 0 := by
  by_contra h
  push_neg at h
  have h0 : ({0} : Set (Fv F v)) ∈ 𝓝 (0 : Fv F v) := Filter.mem_of_superset hU fun t ht => h t ht
  have hop : IsOpen ({0} : Set (Fv F v)) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    rw [Set.mem_singleton_iff.mp hx]
    exact h0
  have : DiscreteTopology (Fv F v) := discreteTopology_of_isOpen_singleton_zero hop
  have hfin : (v.adicCompletionIntegers F : Set (Fv F v)).Finite :=
    (PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F v).finite_of_discrete
  have : CharZero (Fv F v) := charZero_of_injective_algebraMap (algebraMap F (Fv F v)).injective
  have hinf : (v.adicCompletionIntegers F : Set (Fv F v)).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : Fv F v)) Nat.cast_injective
      fun k => natCast_mem _ k
  exact hinf hfin
end LocMassOrdLat
