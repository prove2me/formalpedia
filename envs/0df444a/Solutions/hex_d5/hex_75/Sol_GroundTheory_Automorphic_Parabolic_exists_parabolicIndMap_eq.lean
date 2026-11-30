-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_parabolicIndMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:35:13.597185+00:00
-- url     : https://prove2.me/submissions/70ee16f6-2785-49bd-86ad-1a8cbca0091c

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] {σ : Representation ℂ (levi F n β) W}
  {σ' : Representation ℂ (levi F n β) W'} {σ'' : Representation ℂ (levi F n β) W''}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (f : Representation.IntertwiningMap σ σ') (hf : Injective f)
    (φ : parabolicIndSpace F n β σ') (hφ : ∀ x, ∃ y, f y = (φ : GL (Fin n) F → W') x) :
    ∃ ψ, parabolicIndMap f ψ = φ := by
  choose ψ hψ using hφ
  obtain ⟨h1, K, hK, hφK⟩ := φ.2
  refine ⟨⟨ψ, fun p x => hf ?_, K, hK, fun k hk x => hf ?_⟩, Subtype.ext (funext hψ)⟩
  · show f (ψ ((p : GL (Fin n) F) * x)) = f (inflateTwist F n β σ p (ψ x))
    rw [hψ, h1 p x, inflateTwist_apply, inflateTwist_apply, map_smul,
      Representation.IntertwiningMap.isIntertwining, hψ]
  · rw [hψ, hψ, hφK k hk x]
end GroundTheory.Automorphic.Parabolic
