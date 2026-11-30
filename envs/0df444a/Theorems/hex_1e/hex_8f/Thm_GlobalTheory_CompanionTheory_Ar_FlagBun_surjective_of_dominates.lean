-- Prove2me | Theorems.hex_1e.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_surjective_of_dominates
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.surjective_of_dominates
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:32:51.267241+00:00
-- url     : https://prove2.me/theorems/1e8fd66c-d91d-4751-a488-0cc26603fad2
-- title:
--   Flag Bun: surjective of dominates
-- statement:
--   The Flag Bun construction uses the surjective of dominates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDominatingSurjective.lean#L141-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDominatingSurjective.lean#L141-L175

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_56.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDominatingSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}}
variable {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {Ω' : Type} [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.surjective_of_dominates (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type)
    [Finite κ] (x : κ → Ω) (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X')
    (s' : X' ⟶ Spec (CommRingCat.of ℤ)) (f : X' ⟶ X) (i : Ω →+* Ω') (hc : CoordTie ℤ ξ x)
    (hg : ∀ q : X, genPt ξ ⤳ q) (hp : IsProper s') (hd : Dominates ξ' ξ f i) : Function.Surjective f := by sorry
