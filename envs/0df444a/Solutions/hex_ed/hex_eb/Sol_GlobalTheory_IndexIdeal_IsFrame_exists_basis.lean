-- Prove2me | solution 1 for GlobalTheory.IndexIdeal.IsFrame.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:13:27.725218+00:00
-- url     : https://prove2.me/submissions/8c08b5cd-903f-4012-bd66-17af7626547d

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_d1.hex_65.Thm_GlobalTheory_IndexIdeal_linearIndependent_part
import Theorems.hex_98.hex_e5.Thm_GlobalTheory_IndexIdeal_span_part
import Theorems.hex_50.hex_31.Thm_GlobalTheory_IndexIdeal_span_toCompl
import Theorems.hex_bc.hex_71.Thm_GlobalTheory_IndexIdeal_extChar_toCompl
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt
attribute [local instance] Over.cartesianMonoidalCategory
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
  {Λ : Type} [CommRing Λ] [StarRing Λ] [Algebra ℤ_[ℓ] C] [Algebra ℤ_[ℓ] O] [IsScalarTower ℤ_[ℓ] O C]
  {J : Type} [DecidableEq J] {σ : J → Λ →+* O} (hs : IsSplitting (embC C σ)) (k : J)
namespace GlobalTheory.IndexIdeal
namespace IsFrame
theorem _root_.solution {P : Point ℓ v O Λ} {n : ℕ} {f : (Fin n → ℤ_[ℓ] ⊗[ℤ] Λ) ≃ₗ[ℤ_[ℓ]] P.T}
    (hf : IsFrame P f) :
    ∃ w : Fin n → P.V, LinearIndependent C w ∧ Submodule.span O (Set.range w) = P.latTQuot hs k :=
  ⟨part hs k P.actT f, linearIndependent_part hs k (extChar ℓ (σ k)) (extChar_toCompl ℓ _) P.actT f hf,
    span_part (span_toCompl ℓ Λ) hs k (extChar ℓ (σ k)) (extChar_toCompl ℓ _) P.actT f hf⟩
end IsFrame
end GlobalTheory.IndexIdeal
