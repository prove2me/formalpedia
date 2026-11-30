-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.rComp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:29.056476+00:00
-- url     : https://prove2.me/submissions/1e9b2fda-57d9-41db-b93c-65f28fd38c6b

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory
namespace GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms
theorem _root_.solution {X : Type} [TopologicalSpace X] {m : ℕ} (L : Fin m → LocPot X)
    (s : Fin m → X → X → ℂ) (i : Fin m) (y : X) :
    rComp L s i y = Real.exp 1 - 2 * logNormSec (L i) (s i) y := by
  simp [rComp, normSec, logNormSec, Real.log_pow]
end GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms
