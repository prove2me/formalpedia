-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.fl_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:49:13.911239+00:00
-- url     : https://prove2.me/submissions/5489a359-2891-44fc-b78f-faa0a0e79d4a

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S Polynomial
open ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E]
    [Algebra F E] [TopologicalSpace E] (L : Loc.LocE F E) (hinj : Function.Injective (algebraMap F E))
    {a : F} (ha : algebraMap F E a ∈ L.O) : a ∈ 𝒪[F] := by
  have h1 : IsIntegral 𝒪[F] (algebraMap F E a) := (L.9 _).1 ha
  have h2 : IsIntegral 𝒪[F] a := (isIntegral_algebraMap_iff hinj).1 h1
  exact (Valuation.integer.integers _).mem_of_integral h2
end PI.UnitaryGroupMassFormula.CntFormula
