-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.famSemi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:50.399618+00:00
-- url     : https://prove2.me/submissions/37d0c6a8-b931-460d-a907-300c3c663292

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_31.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PFamSemi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution :
    FamSemi := by
  intro Z S p R₁ R₂ R₃ _ _ _ I J K
  refine ⟨fun τ ρ => ?_, fun ρ τ => ?_⟩
  · refine ⟨⟨fun s => ⟨fun A => (ρ.app A.U s).comp ((τ.deg s).app A), ?_⟩, ?_⟩, fun _ _ _ => rfl⟩
    · intro A B t a
      change Sec.res t.g (ρ.app B.U s ((τ.deg s).app B a)) = ρ.app A.U s ((τ.deg s).app A (Sec.res t.k a))
      rw [ρ.nat t.g s, (τ.deg s).nat t a]
    · intro A s t a
      change Sec.map (K.d s t) (ρ.app A.U s ((τ.deg s).app A a)) =
        ρ.app A.U t ((τ.deg t).app A (Sec.map (I.d s t) a))
      rw [ρ.comm A.U s t, τ.comm A s t a]
  · refine ⟨⟨fun s => ⟨fun A => ((τ.deg s).app A).comp (ρ.app A.V s), ?_⟩, ?_⟩, fun _ _ _ => rfl⟩
    · intro A B t a
      change Sec.res t.g ((τ.deg s).app B (ρ.app B.V s a)) = (τ.deg s).app A (ρ.app A.V s (Sec.res t.k a))
      rw [(τ.deg s).nat t, ρ.nat t.k s]
    · intro A s t a
      change Sec.map (K.d s t) ((τ.deg s).app A (ρ.app A.V s a)) =
        (τ.deg t).app A (ρ.app A.V t (Sec.map (I.d s t) a))
      rw [τ.comm A s t, ρ.comm A.V s t]
end UpperTheory.Gal.TranscendenceTraces
