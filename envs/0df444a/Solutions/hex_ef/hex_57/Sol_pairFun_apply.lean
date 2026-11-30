-- Prove2me | solution 1 for pairFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:04:34.52598+00:00
-- url     : https://prove2.me/submissions/a8a10d65-49b0-444e-bc9d-5f33ef25357b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem solution {n : ℕ} (u v : Fin n → L2N) (ω : Fin n → ℂ) (T : L2N →L[ℂ] L2N) :
    pairFun u v ω T = ∑ i, ω i * ⟪u i, T (v i)⟫_ℂ := by
  simp [pairFun]
