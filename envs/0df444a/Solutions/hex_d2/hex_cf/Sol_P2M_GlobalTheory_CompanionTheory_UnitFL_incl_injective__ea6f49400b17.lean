-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnitFL_incl_injective__ea6f49400b17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:15:05.048208+00:00
-- url     : https://prove2.me/submissions/3751aac0-0a2d-4506-abe6-60d3ec0cee5d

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
theorem _root_.solution {n : ℕ} :
    Function.Injective (incl : GL (Fin n) k → GL (Fin n) E) := by
  intro a b e
  apply Units.ext
  ext i j
  apply (algebraMap k E).injective
  exact congrArg (fun M : GL (Fin n) E => (M : Matrix (Fin n) (Fin n) E) i j) e
end GlobalTheory.CompanionTheory.UnitFL
