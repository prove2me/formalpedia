-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.mem_grLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:38:44.78766+00:00
-- url     : https://prove2.me/submissions/cf8ad4c7-0be7-4915-aecd-3f3d18bd0691

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution {n : ℕ} (L : Submodule O V) (b : Basis (Fin n) C V) (i : Fin n) {x : V}
    (hx : x ∈ L) (hF : x ∈ b.flag i.succ) : b.repr x i ∈ grLat L b i :=
  ⟨x, ⟨hx, hF⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
