-- Prove2me | solution 1 for GlobalTheory.LocGL.isGeneric_twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:09:21.766463+00:00
-- url     : https://prove2.me/submissions/4c1b41d7-225d-4308-85a4-03e2bee455bb

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_00.hex_0c.Thm_GlobalTheory_LocGL_isGenericFor_twist_iff
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
variable [TopologicalSpace k]
namespace GlobalTheory.LocGL
theorem _root_.solution {π : Representation ℂ (GL (Fin N) k) V} (χ : kˣ →* ℂˣ) :
    IsGeneric (twist π (detChar (Fin N) χ)) ↔ IsGeneric π := by
  unfold IsGeneric
  exact exists_congr fun ψ => and_congr_right fun _ => and_congr_right fun _ => isGenericFor_twist_iff χ
end GlobalTheory.LocGL
