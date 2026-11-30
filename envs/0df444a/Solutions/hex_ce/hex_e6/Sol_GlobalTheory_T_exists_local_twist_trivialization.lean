-- Prove2me | solution 1 for GlobalTheory.T.exists_local_twist_trivialization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:54.85321+00:00
-- url     : https://prove2.me/submissions/349120b1-ef89-4035-b500-3496bfdefee1

import Mathlib
import Definitions.hex_8e.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalTwistTrivialization
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_19.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalTwistTrivializationStatement
import Theorems.hex_b2.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_RootsBase_frame_values


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (κ : Type) (x : κ → Ω) (L : Lat ξ E) (m r n : ℕ) (V : Submodule Ω E) (φ : Fin n → Module.Dual Ω E) (cb : Fin r → E), IsTwistGen ξ x L m φ → L.IsVB r V → LinearIndependent Ω cb → Submodule.span Ω (Set.range cb) = V → ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → ∃ (T : Matrix (Fin r) (Fin r) Ω) (C : Matrix (Fin r) (Fin n) Ω), IsUnit T.det ∧ L.IsFrameAt (colFrame cb T) p ∧ (∀ a b, ((Matrix.of fun a b => φ a (cb b)) * T) a b / x c ^ m ∈ regAt ξ p) ∧ (∀ a b, C a b ∈ regAt ξ p) ∧ ∀ a b, ∑ k, C a k * (((Matrix.of fun a b => φ a (cb b)) * T) k b / x c ^ m) = if a = b then 1 else 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsBase.frame_values | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsBase.frame_values | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsBase.frame_values <;> assumption)
end _root_.GlobalTheory.T
