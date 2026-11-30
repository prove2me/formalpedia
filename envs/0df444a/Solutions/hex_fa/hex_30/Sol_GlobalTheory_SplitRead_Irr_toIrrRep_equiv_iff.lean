-- Prove2me | solution 1 for GlobalTheory.SplitRead.Irr.toIrrRep_equiv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:52.539124+00:00
-- url     : https://prove2.me/submissions/7ab7f852-27f9-4171-b825-e112eb706f97

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitRead
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh GlobalTheory.RowTie GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [instance] Irr.acg Irr.mod
variable {k}
namespace GlobalTheory.SplitRead
namespace Irr
theorem _root_.solution {n : ℕ} (π π' : Irr k n) :
    π.toIrrRep ≈ π'.toIrrRep ↔ Nonempty (π.π.Equiv π'.π) := Iff.rfl
end Irr
end GlobalTheory.SplitRead
