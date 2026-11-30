-- Prove2me | solution 1 for IsBesselSol.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:33:10.043462+00:00
-- url     : https://prove2.me/submissions/2464de4f-4378-4513-a90e-4b871fdc16d6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
namespace IsBesselSol
theorem _root_.solution {k : ℝ} {n : ℤ} {R R' : ℝ} {f f' : ℝ → ℂ} (h : IsBesselSol k n R f f')
    (hR : R' ≤ R) : IsBesselSol k n R' f f' := fun ρ hρ => h ρ ⟨hρ.1, hρ.2.trans_le hR⟩
end IsBesselSol
