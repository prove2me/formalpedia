-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.hodgeTateFromSandwich_of_admissibility_implication
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:48.359557+00:00
-- url     : https://prove2.me/submissions/b48bf007-68bd-4db4-80cf-82722a41abe4

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_61.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_second_part_iff_bundles
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_CData_phOf_integrable
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A Cb : ℝ)
    (hS : (adm1 D ∧ adm6 D ∧ adm8 D) → DiscreteSeriesDecayBound D → LocalProjectorRealPlace D → StepsB n₀ A Cb) : HodgeTateFromSandwich D n₀ A Cb := by
  intro hadm hdec hloc
  rw [second_part_iff_bundles]
  intro X hX
  refine ⟨fun h1 => ?_, fun hP T hT => ?_⟩
  · apply X.phOf_integrable
    intro v
    exact (hloc X.I.n (X.I.ε v) (X.lam v) (hX.1.2.2.2.2.1 v) (X.H v) (X.σ v) (hX.2.1.1 v) (X.w v) (hX.2.1.2.1 v) X.h
      (hX.2.2 v) (h1 v)).1
  · obtain ⟨s1, s2, s3⟩ := hS hadm hdec hloc X hX hP.1 hP.2
    have hp := s1 T hT
    obtain ⟨κ, -⟩ := s2 T hT hp
    have hfd : FiniteDimensional ℂ (X.I.eHom X.σs X.μf X.fund X.R X.Re) :=
      hadm.2.2 X.I n₀ A X.b X.lam X.g X.g₀ X.e X.H X.σ X.w X.Hs X.σs X.tens X.μf X.fund X.R X.Re hX.1 hX.2.1
    exact ⟨hp, Module.Finite.equiv κ, κ.finrank_eq.symm, s3 T hT hp⟩
end Formalism.MainNotions.BridgeLemma
