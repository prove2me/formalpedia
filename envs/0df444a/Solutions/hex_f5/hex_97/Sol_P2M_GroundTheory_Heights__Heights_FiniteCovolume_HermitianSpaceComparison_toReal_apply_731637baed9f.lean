-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_toReal_apply_731637baed9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:57:03.817653+00:00
-- url     : https://prove2.me/submissions/36248acd-8d63-4651-b193-33e371c5f9f8

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
omit [NumberField F] [IsTotallyReal F] [IsTotallyComplex E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
theorem _root_.solution (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N)
    (g : IndefiniteRowSideFullHecke.FiniteCovolume.unitaryGroup V) (w : InfinitePlace E) :
    ((IndefiniteRowSideFullHecke.FiniteCovolume.toReal V g : IndefiniteRowSideFullHecke.FiniteCovolume.RealPts V) :
      InfinitePlace E → GL (Fin N) ℂ) w = Matrix.GeneralLinearGroup.map w.embedding (g : GL (Fin N) E) :=
  rfl
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
