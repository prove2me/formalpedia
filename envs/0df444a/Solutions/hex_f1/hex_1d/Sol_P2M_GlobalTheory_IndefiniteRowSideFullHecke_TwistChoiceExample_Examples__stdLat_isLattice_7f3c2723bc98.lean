-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__stdLat_isLattice_7f3c2723bc98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:58.316488+00:00
-- url     : https://prove2.me/submissions/38026b53-3fc2-40b6-9daf-73f807ab88e5

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {fc : DefSub A → DefFace Bs}
open GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.Examples₂
variable (K) (v0 : InfinitePlace K)
omit [StarRing K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.Examples₂
theorem _root_.solution : Submodule.IsLattice K (stdLat K) where
  fg := Submodule.fg_span (Set.finite_range _)
  span_eq_top := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin 1)).span_eq]
    exact Submodule.span_mono Submodule.subset_span
end GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.Examples₂
