-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.an_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:10.178923+00:00
-- url     : https://prove2.me/submissions/0a5586ec-92d4-4475-9f3d-b5627cf639c3

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.AlmostFinite
theorem _root_.solution (c : R) : AN c (⊥ : Submodule R M) := fun N hN =>
  ⟨0, ⊥, Submodule.fg_bot, bot_le, fun x hx => by
    have h := hN hx
    simp only [Submodule.mem_bot] at h
    simp [h]⟩
end GlobalTheory.CompanionTheory.AlmostFinite
