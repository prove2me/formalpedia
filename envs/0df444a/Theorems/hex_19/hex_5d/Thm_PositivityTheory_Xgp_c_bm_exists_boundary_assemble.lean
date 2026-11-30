-- Prove2me | Theorems.hex_19.hex_5d.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_assemble
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.assemble
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:57.653848+00:00
-- url     : https://prove2.me/theorems/195d4d57-d0ba-5356-ba83-1fb6b28a51b6
-- title:
--   c bm exists boundary: assemble
-- statement:
--   The c bm exists boundary construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/HoloOnLocMono.lean#L76-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/HoloOnLocMono.lean#L76-L386

import Mathlib
import Definitions.hex_61.hex_00.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnPot
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_f5.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open Filter Topology

theorem PositivityTheory.Xgp.c_bm_exists_boundary.assemble {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)} {n : ℕ}
    (Rb : AnLogRes P ⊤ n) (Bc : Set ((Σ k, J k) → ℂ))
    (htor : ∀ z ∈ Bc, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → (fun p : Σ k, J k => c p.1 * z p) ∈ Bc)
    (hconj : ∀ z ∈ Bc, (fun p => starRingEnd ℂ (z p)) ∈ Bc) (nb : ℕ) (W : Fin nb → Set Rb.X)
    (hloc : ∀ x₀ : Rb.X, ∃ (ψ : OpenPartialHomeomorph Rb.X (Fin n → ℂ)) (σ : Fin nb → Option (Fin n)),
      IsCompatChart Rb.A ψ ∧ x₀ ∈ ψ.source ∧ ψ.source ⊆ Rb.U x₀ ∧
      (∀ k k' i, σ k = some i → σ k' = some i → k = k') ∧
      (∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) ∧
      (∀ y ∈ ψ.source, Rb.lift x₀ y ∈ Bc ↔ locMono ψ σ y = 0) ∧
      (∀ (G : MvPolynomial (Σ k, J k) ℂ) (a : K → ℕ), ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog G a →
        (∀ z ∈ Bc, MvPolynomial.eval z G = 0) →
        ∃ v : Rb.X → ℂ, Rb.A.HoloOn ψ.source v ∧ ∀ y ∈ ψ.source,
          MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y) ∧
      ∃ (G : MvPolynomial (Σ k, J k) ℂ) (a : K → ℕ) (v : Rb.X → ℂ), ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog G a ∧
        (∀ z ∈ Bc, MvPolynomial.eval z G = 0) ∧ Rb.A.HoloOn ψ.source v ∧ v x₀ ≠ 0 ∧
        ∀ y ∈ ψ.source, MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y) :
    ∃ (L : LocPot Rb.X) (s : Rb.X → Rb.X → ℂ), IsPotential Rb.A L ∧ IsSection Rb.A L s ∧
      IsSNC Rb.A L s (fun _ => 1) W ∧ (∀ p, logNormSec L s p ≤ 0) ∧ (∀ p, p ∈ bdry s ↔ Rb.lift p p ∈ Bc) ∧
      ∀ p p', SameOrbit (Rb.lift p' p') (fun q => starRingEnd ℂ (Rb.lift p p q)) → rW L s p' = rW L s p := by sorry
