-- Prove2me | Theorems.hex_1f.hex_5d.Thm_PolyaBridge_SpectralDiscrete_orthonormal_card_bound_of_compact
-- name    : PolyaBridge.SpectralDiscrete.orthonormal_card_bound_of_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:05.975634+00:00
-- url     : https://prove2.me/theorems/1f5de858-1020-5095-9e0a-1dfbb27b62d4
-- title:
--   Spectral Discrete: orthonormal card bound of compact
-- statement:
--   An orthonormal family contained in a fixed compact set has uniformly bounded size.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6606-L6635
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6606-L6635

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.SpectralDiscrete.orthonormal_card_bound_of_compact {K : Set H} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {j : ℕ} {e : Fin j → H}, Orthonormal ℝ e →
      (∀ i, e i ∈ K) → j ≤ N := by sorry
