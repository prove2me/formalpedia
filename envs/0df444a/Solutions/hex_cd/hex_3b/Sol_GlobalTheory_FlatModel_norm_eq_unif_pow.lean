-- Prove2me | solution 1 for GlobalTheory.FlatModel.norm_eq_unif_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:42:56.423265+00:00
-- url     : https://prove2.me/submissions/e9a5a865-2070-4822-81bc-53dc0a38c439

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_2b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHolds
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
theorem _root_.solution (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (φ : O →+* 𝓞_ℂ_[p]) {n : O} (hn : n ≠ 0) :
    ∃ m : ℕ, ‖((φ n : 𝓞_ℂ_[p]) : ℂ_[p])‖ = ‖((φ ϖ : 𝓞_ℂ_[p]) : ℂ_[p])‖ ^ m := by
  have hle : ∀ c : 𝓞_ℂ_[p], ‖(c : ℂ_[p])‖ ≤ 1 := by
    intro c
    have : Valued.v (c : ℂ_[p]) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 c.2
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
    have h3 := (Valuation.RankOne.strictMono (Valued.v (R := ℂ_[p]))).monotone
      ((Valued.v (R := ℂ_[p])).restrict_le_iff.2
        (show Valued.v (c : ℂ_[p]) ≤ Valued.v (1 : ℂ_[p]) by simpa using this))
    have h4 : ((Valuation.RankOne.hom (Valued.v (R := ℂ_[p]))
        ((Valued.v (R := ℂ_[p])).restrict 1) : NNReal) : ℝ) = 1 := by simp
    rw [← h4]
    exact_mod_cast h3
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hϖ
  refine ⟨m, ?_⟩
  have hm' : φ (u : O) * φ (↑u⁻¹ : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hm : ((φ (u : O) : 𝓞_ℂ_[p]) : ℂ_[p]) * ((φ (↑u⁻¹ : O) : 𝓞_ℂ_[p]) : ℂ_[p]) = 1 := by
    have := congrArg (fun z : 𝓞_ℂ_[p] => (z : ℂ_[p])) hm'
    simpa using this
  have hu : ‖((φ (u : O) : 𝓞_ℂ_[p]) : ℂ_[p])‖ = 1 := by
    have a1 := hle (φ u)
    have a2 := hle (φ ↑u⁻¹)
    have hn' := congrArg norm hm
    rw [norm_mul, norm_one] at hn'
    nlinarith [norm_nonneg ((φ (u : O) : 𝓞_ℂ_[p]) : ℂ_[p]),
      norm_nonneg ((φ (↑u⁻¹ : O) : 𝓞_ℂ_[p]) : ℂ_[p])]
  rw [map_mul, map_pow]
  push_cast
  rw [norm_mul, norm_pow, hu]
  ring
