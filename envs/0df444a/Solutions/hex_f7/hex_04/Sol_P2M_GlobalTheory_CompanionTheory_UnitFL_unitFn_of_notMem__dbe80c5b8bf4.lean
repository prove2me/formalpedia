-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:16.92922+00:00
-- url     : https://prove2.me/submissions/e0b1b7dc-d819-40e4-8333-8fb0aad4f723

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {x : GL (Fin n) F}
    (hx : x ∉ unitGL (n := Fin n) F) : unitFn (n := Fin n) F x = 0 :=
  Set.indicator_of_notMem (s := ((unitGL (n := Fin n) F : Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F)))
    hx _
end GlobalTheory.CompanionTheory.UnitFL
