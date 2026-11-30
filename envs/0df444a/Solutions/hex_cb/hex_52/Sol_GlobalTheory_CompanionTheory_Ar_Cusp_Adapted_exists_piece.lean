-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Adapted.exists_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:43:22.747474+00:00
-- url     : https://prove2.me/submissions/c04675bb-d335-4b46-8fe9-e87b5897be1e

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.M (LocPot)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} {M : XModel D} {P : PotentialCharts M.atlas} {S : Fin P.N → Finset (Fin D.n)}
namespace GlobalTheory.CompanionTheory.Ar.Cusp
namespace Adapted
theorem _root_.solution (h : Adapted M P S) (h' : FromSnc M P) (j : Fin P.N) :
    ∃ (a : Fin D.nCharts) (t₀ : Fin D.n → ℂ) (ε : ℝ), ‖t₀‖ ≤ 1 / 2 ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ i : Fin D.n, (i : ℕ) < (D.chart a).a → t₀ i ≠ 0 → 2 * ε ≤ ‖t₀ i‖) ∧
      ((∀ t ∈ (P.chart j).target, (P.chart j).symm t = M.proj ((D.chart a).γ (t₀ + (ε : ℂ) • t))) ∨
        ∀ t ∈ (P.chart j).target, (P.chart j).symm t = M.proj (conjVec ((D.chart a).γ (t₀ + (ε : ℂ) • star t)))) ∧
      ∀ i, i ∈ S j ↔ (i : ℕ) < (D.chart a).a ∧ t₀ i = 0 := by
  obtain ⟨hj, a, t₀, ε, h₀, hε, hε', hsep, hγ⟩ := h' j
  exact ⟨a, t₀, ε, h₀, hε, hε', hsep, hγ, h.mem_iff_of_piece hj h₀ hε hε' hsep hγ⟩
end Adapted
end GlobalTheory.CompanionTheory.Ar.Cusp
