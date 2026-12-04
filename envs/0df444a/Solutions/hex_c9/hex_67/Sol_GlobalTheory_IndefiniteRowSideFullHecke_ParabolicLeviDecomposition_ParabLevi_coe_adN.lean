-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.coe_adN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:15.821926+00:00
-- url     : https://prove2.me/submissions/b1e338c2-7f89-4574-ad4c-35381596318b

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
theorem _root_.solution (q : P.M) (X : P.lieN) :
    (P.adN q X : Matrix (Fin r) (Fin r) k) = q.1.1 * X * (q.1⁻¹ : GL (Fin r) k).1 := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
