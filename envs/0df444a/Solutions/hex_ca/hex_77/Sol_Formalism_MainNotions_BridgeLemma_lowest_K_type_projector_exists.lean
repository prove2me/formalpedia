-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lowest_K_type_projector_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:23:45.946727+00:00
-- url     : https://prove2.me/submissions/4a3c6bf2-9b93-437a-a97a-833d6706183a

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) :
    X.LowProj := by
  intro v
  have hfd : FiniteDimensional ℂ (lowKSub (X.I.ε v) (X.lam v) (X.σ v)) :=
    (h2 X.I.n (X.I.ε v) (X.lam v) (hX.1.2.2.2.2.1 v) (X.H v) (X.σ v) (hX.2.1.1 v)).1.1
  refine ⟨(lowKSub (X.I.ε v) (X.lam v) (X.σ v)).starProjection, ?_, ?_, ?_⟩
  · exact (lowKSub (X.I.ε v) (X.lam v) (X.σ v)).isIdempotentElem_starProjection
  · intro x y
    exact Submodule.inner_starProjection_left_eq_right _ x y
  · exact Submodule.range_starProjection _
end Formalism.MainNotions.BridgeLemma
