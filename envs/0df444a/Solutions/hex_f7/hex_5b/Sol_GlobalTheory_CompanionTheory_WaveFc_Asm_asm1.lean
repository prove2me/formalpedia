-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.asm1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:03.286243+00:00
-- url     : https://prove2.me/submissions/0a28c447-bd1f-40b2-8247-784b8f1f8f0a

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_78.hex_cb.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution : Asm1 := by
  intro hFC hAC hFc hW hC hO hCp hSB hP hCT hCJ hFr hOF hIbp hD hL hU hR hSG n E f hf hcf
  letI : MeasurableSpace (G n) := borel _
  haveI : BorelSpace (G n) := ⟨rfl⟩
  haveI : LocallyCompactSpace (Mat n) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  haveI : LocallyCompactSpace (G n) := inferInstanceAs (LocallyCompactSpace (Mat n)ˣ)
  let μ : Measure (G n) := Measure.haar
  haveI := FiniteDimensional.complete ℂ E.V
  obtain ⟨c, hc⟩ := hSB n μ E hL hU hR
  obtain ⟨hrep, Ω, T, hden, hsym, hinv, hT, hΩ⟩ := hCT n μ E.V hL hU hR hSG hP hFr hC hO hCp hOF hIbp hD
  obtain ⟨F⟩ := hFC (Lp E.V 2 μ) (Msob μ E.V) Ω T hden hsym hinv hT
  exact core E hL hU hR hSG hAC hFc hW hC hO hCp hP hCJ F hrep hΩ hT c hc hf hcf
end GlobalTheory.CompanionTheory.WaveFc.Asm
