-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.fromSpec_notMem_basicOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:13:38.787984+00:00
-- url     : https://prove2.me/submissions/f9019063-3bba-482d-b70f-e7dcb2d3167a

import Mathlib
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U)
    (f : Γ(Z, ⊤)) (P : PrimeSpectrum Γ(Z, U)) :
    hU.fromSpec P ∉ Z.basicOpen f ↔
      Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f ∈ P.asIdeal := by
  have hmem : hU.fromSpec P ∈ U := by
    have : hU.fromSpec P ∈ Set.range hU.fromSpec := ⟨P, rfl⟩
    rwa [hU.range_fromSpec] at this
  have h := hU.fromSpec_preimage_basicOpen (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f)
  have h2 : hU.fromSpec P ∈ Z.basicOpen (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f) ↔
      Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f ∉ P.asIdeal := by
    rw [← PrimeSpectrum.mem_basicOpen, ← h]
    rfl
  rw [Scheme.basicOpen_res] at h2
  have h3 : hU.fromSpec P ∈ U ⊓ Z.basicOpen f ↔ hU.fromSpec P ∈ Z.basicOpen f :=
    ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩
  rw [← h3, h2, not_not]
end GlobalTheory.CompanionTheory.Ar.Flat
