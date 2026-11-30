-- Prove2me | Theorems.hex_1e.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:08:50.064031+00:00
-- url     : https://prove2.me/theorems/1e54564a-d806-5511-a11e-51afea359c8f
-- title:
--   Wedge Frame: wedge frame
-- statement:
--   The Wedge Frame construction uses the wedge frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L77-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L77-L150

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame

theorem GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_frame : ∀ (Ω E : Type) [Field Ω] [AddCommGroup E] [Module Ω E] (R : Subring Ω)
    [IsLocalRing R] (A : Submodule R E) (p : ℕ) (v : Fin p → E) (α : Ω),
    LinearIndependent Ω v → (∀ y ∈ A, y ∈ Submodule.span Ω (Set.range v)) → α ≠ 0 →
    Submodule.span R {w : ⋀[Ω]^p E | ∃ b : Fin p → E, (∀ i, b i ∈ A) ∧
      w = exteriorPower.ιMulti Ω p b} = Submodule.span R {α • exteriorPower.ιMulti Ω p v} →
    ∃ P : Matrix (Fin p) (Fin p) Ω, LinearIndependent Ω (fun i => ∑ j, P i j • v j) ∧
      A = Submodule.span R (Set.range fun i => ∑ j, P i j • v j) ∧
      ∃ c : Ω, c ∈ R ∧ c⁻¹ ∈ R ∧ c ≠ 0 ∧ P.det = c * α := by sorry
