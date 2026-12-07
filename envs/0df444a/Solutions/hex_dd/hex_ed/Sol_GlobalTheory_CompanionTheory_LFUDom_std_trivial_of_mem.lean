-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.std_trivial_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:11.016546+00:00
-- url     : https://prove2.me/submissions/71e4e3a4-503a-40a5-8e64-05ebb7815a91

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_4d.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DigitCharacterSumValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) {x : F} (hx : x ∈ 𝒪[F]) :
    ψ x = 1 := by
  obtain ⟨hc, h1, h0⟩ := hψ
  refine isTrivialOn_addCharConductor hc h1 x ?_
  rw [h0]
  exact mem_valBall_zero_iff.2 hx
end GlobalTheory.CompanionTheory.LFUDom
