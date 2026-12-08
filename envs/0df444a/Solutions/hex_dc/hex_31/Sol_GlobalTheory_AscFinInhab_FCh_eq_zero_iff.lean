-- Prove2me | solution 1 for GlobalTheory.AscFinInhab.FCh_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:58:37.397492+00:00
-- url     : https://prove2.me/submissions/47bd0431-2282-4ce5-9a49-2439a9654dcd

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Theorems.hex_77.hex_16.Thm_GlobalTheory_AscFinInhab_finPart_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinInhab
open scoped Classical
open Topology
variable {D : D7}
namespace GlobalTheory.AscFinInhab
theorem _root_.solution {m n : ℕ} (u : Mx D m n) : FCh D m n u = 0 ↔ u.map (finPart D) = 0 := by
  constructor
  · intro h
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply, finPart_eq_zero_iff]
    intro k
    exact congrFun (congrFun (congrFun h i) j) k
  · intro h
    funext i j k
    have h1 : finPart D (u i j) = 0 := by
      exact congrFun (congrFun h i) j
    rw [finPart_eq_zero_iff] at h1
    exact h1 k
end GlobalTheory.AscFinInhab
