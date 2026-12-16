-- Prove2me | solution 2 for GlobalTheory.LKTrip.exists_algEquiv_extending_padicAlgCl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:35:57.036536+00:00
-- url     : https://prove2.me/submissions/97c97b4a-436d-4db3-8e80-789b911bd2a0

import Mathlib
import Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokLen
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open GlobalTheory GlobalTheory.LKTrip
theorem _root_.solution {p : ℕ} [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (φ : E →ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ x : E, σ x = φ x := by
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits (F := ℚ_[p]) (E := PadicAlgCl p)
    (K := PadicAlgCl p) (L := E) (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) φ
  refine ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), fun x => ?_⟩
  simpa using DFunLike.congr_fun hψ x
