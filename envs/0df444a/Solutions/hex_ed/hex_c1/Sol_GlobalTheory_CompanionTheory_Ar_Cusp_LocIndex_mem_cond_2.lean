-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex.mem_cond
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:53.317139+00:00
-- url     : https://prove2.me/submissions/2bb4c783-beca-48d0-841a-bc80a59ba5ba

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_b7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexAtSinglePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex
variable {L : Type} [Field L] [NumberField L] {W : Type} [AddCommGroup W] [Module (𝓞 L) W]
theorem solution {A B : Submodule (𝓞 L) W} {u : 𝓞 L} :
    u ∈ cond A B ↔ ∀ x ∈ A, u • x ∈ B := by 
  exact Iff.rfl
