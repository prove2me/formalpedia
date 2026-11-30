-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.mul_entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:27:27.21752+00:00
-- url     : https://prove2.me/submissions/3221bc43-4bef-4c63-8a85-3fee9af5372a

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {Ω : Type} [Field Ω] (R : Subring Ω) {a b c : ℕ} {Y : Matrix (Fin a) (Fin b) Ω}
    {Z : Matrix (Fin b) (Fin c) Ω} (hY : ∀ i j, Y i j ∈ R) (hZ : ∀ i j, Z i j ∈ R) (i : Fin a) (j : Fin c) :
    (Y * Z) i j ∈ R := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => R.mul_mem (hY i k) (hZ k j)
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
