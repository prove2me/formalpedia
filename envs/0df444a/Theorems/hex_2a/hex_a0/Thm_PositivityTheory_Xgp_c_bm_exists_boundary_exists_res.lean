-- Prove2me | Theorems.hex_2a.hex_a0.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_exists_res
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.exists_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:50:00.964137+00:00
-- url     : https://prove2.me/theorems/2aa00c6b-b91d-5016-8fc5-d378b5ed84bf
-- title:
--   c bm exists boundary: exists res
-- statement:
--   The c bm exists boundary construction uses the exists res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/EvalFam.lean#L12-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/EvalFam.lean#L12-L337

import Mathlib
import Definitions.hex_00.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncModelEmbeddedLogResolution
import Definitions.hex_95.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlkDegLeTotalDegree
import Definitions.hex_f5.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
import Definitions.hex_f1.hex_34.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_EvalFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.SncRes
set_option maxHeartbeats 1000000

theorem PositivityTheory.Xgp.c_bm_exists_boundary.exists_res {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
    (x : (Σ k, ι k) → Ω) (e : ℕ) (J : Ideal (MRing ι)) (hP : IsArithVar (mCoordIdeal x) (e + 1))
    (hJ : IsMultiHomogIdeal J) (hJP : ¬ J ≤ mCoordIdeal x) (hsnc : IsSncModel x e J) :
    ∃ (Rb : AnLogRes (mCoordIdeal x) ⊤ e) (nb : ℕ) (W : Fin nb → Set Rb.X), ∀ x₀ : Rb.X,
      ∃ (ψ : OpenPartialHomeomorph Rb.X (Fin e → ℂ)) (σ : Fin nb → Option (Fin e)),
      IsCompatChart Rb.A ψ ∧ x₀ ∈ ψ.source ∧ ψ.source ⊆ Rb.U x₀ ∧
      (∀ k k' i, σ k = some i → σ k' = some i → k = k') ∧
      (∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) ∧
      (∀ y ∈ ψ.source, Rb.lift x₀ y ∈ mcPts (mCoordIdeal x) ∩ mcPts J ↔ locMono ψ σ y = 0) ∧
      (∀ (G : MvPolynomial (Σ k, ι k) ℂ) (a : K → ℕ), IsMultiHomog G a →
        (∀ z ∈ mcPts (mCoordIdeal x) ∩ mcPts J, MvPolynomial.eval z G = 0) →
        ∃ v : Rb.X → ℂ, Rb.A.HoloOn ψ.source v ∧ ∀ y ∈ ψ.source,
          MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y) ∧
      ∃ (G : MvPolynomial (Σ k, ι k) ℂ) (a : K → ℕ) (v : Rb.X → ℂ), IsMultiHomog G a ∧
        (∀ z ∈ mcPts (mCoordIdeal x) ∩ mcPts J, MvPolynomial.eval z G = 0) ∧ Rb.A.HoloOn ψ.source v ∧
        v x₀ ≠ 0 ∧ ∀ y ∈ ψ.source, MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y := by sorry
