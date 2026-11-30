-- Prove2me | solution 1 for GlobalTheory.T.freeSch_hom_ext_of_etale_covering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:03.546747+00:00
-- url     : https://prove2.me/submissions/98cdfa35-ce94-4f1e-9684-04f2b0dafdac

import Mathlib
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCovering
import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCoveringStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {S : Scheme.{0}} (F : GlobalTheory.EtC.Shv R) (φ ψ : GlobalTheory.EtC.Tr.freeSch R S ⟶ F) (T : Sieve S), T ∈ Scheme.etaleTopology S → (∀ ⦃V : Scheme.{0}⦄ (v : V ⟶ S), T v → (GlobalTheory.EtC.free R).map (yoneda.map v) ≫ φ = (GlobalTheory.EtC.free R).map (yoneda.map v) ≫ ψ) → φ = ψ := by
  first | (exact @GlobalTheory.EtC.Tr.free_hom_ext_of_covering) | (exact GlobalTheory.EtC.Tr.free_hom_ext_of_covering) | (intros; apply GlobalTheory.EtC.Tr.free_hom_ext_of_covering  <;> assumption)
end _root_.GlobalTheory.T
