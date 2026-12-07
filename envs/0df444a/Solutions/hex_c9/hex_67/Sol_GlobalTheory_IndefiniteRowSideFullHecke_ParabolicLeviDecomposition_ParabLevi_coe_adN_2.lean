-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.coe_adN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:19.461894+00:00
-- url     : https://prove2.me/submissions/f93a111c-2b6c-4de5-bea6-0e295a7b55ff

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
open GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
variable {k : Type} [Field k] {r : ℕ} (P : ParabLevi k r)
theorem solution (q : P.M) (X : P.lieN) :
    (P.adN q X : Matrix (Fin r) (Fin r) k) = q.1.1 * X * (q.1⁻¹ : GL (Fin r) k).1 := by 
  rfl
