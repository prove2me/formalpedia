-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ProIso.nonempty_of_forall_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:14.490318+00:00
-- url     : https://prove2.me/submissions/b4457249-97a4-47c7-a2e7-824c9845fe74

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_c7.hex_ff.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CrtGood
import Definitions.hex_a8.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometries
import Theorems.hex_47.hex_bc.Thm_PositivityTheory_UnitarySelfGeneration_tw_crt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
namespace ProIso
theorem _root_.solution : ∀ (O : Type) [CommRing O] (L L' : Type) [AddCommGroup L] [Module O L] [AddCommGroup L'] [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L'), (∀ p : ℕ, p.Prime → Nonempty (ProIsoAt p O B B')) → Nonempty (ProIso O B B') :=
  @PositivityTheory.UnitarySelfGeneration.tw_crt
end ProIso
end GlobalTheory.CompanionTheory.Ar
