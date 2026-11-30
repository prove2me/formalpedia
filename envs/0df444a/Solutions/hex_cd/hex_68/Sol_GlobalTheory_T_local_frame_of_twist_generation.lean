-- Prove2me | solution 1 for GlobalTheory.T.local_frame_of_twist_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:17:34.415399+00:00
-- url     : https://prove2.me/submissions/c006f5fe-4290-4731-a1aa-f36fdfd008ab

import Mathlib
import Definitions.hex_17.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGeneration
import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_bd.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGenerationStatement
import Theorems.hex_27.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_frames_at_point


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
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) {E : Type} [AddCommGroup E]
    [Module Ω E] {κ : Type} (x : κ → Ω) (L : GlobalTheory.CompanionTheory.Ar.Lat ξ E) (m n r : ℕ) (V : Submodule Ω E)
    (φ : Fin n → Module.Dual Ω E) (cc : Fin r → E) (hV : L.IsVB r V) (hli : LinearIndependent Ω cc)
    (hsp : Submodule.span Ω (Set.range cc) = V) (hG : IsTwistGen ξ x L m φ) (P : Cpt ξ) (c₁ : κ)
    (hc : InChart ξ x c₁ P),
    ∃ (T : Matrix (Fin r) (Fin r) Ω) (C : Matrix (Fin n) (Fin r) Ω) (B : Matrix (Fin r) (Fin n) Ω),
      T.det ≠ 0 ∧ Matrix.of (fun j a => φ j (cc a)) * T = (x c₁ ^ m) • C ∧ B * C = 1 ∧
        (∀ j a, C j a ∈ regAt ξ P) ∧ ∀ a j, B a j ∈ regAt ξ P := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_at_point | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_at_point | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_at_point <;> assumption)
end _root_.GlobalTheory.T
