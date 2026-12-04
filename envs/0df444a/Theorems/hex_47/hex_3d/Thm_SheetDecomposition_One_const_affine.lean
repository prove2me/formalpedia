-- Prove2me | Theorems.hex_47.hex_3d.Thm_SheetDecomposition_One_const_affine
-- name    : SheetDecomposition.One.const_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:04.083353+00:00
-- url     : https://prove2.me/theorems/473db831-06b1-5f01-b7f7-feedcafa1195
-- title:
--   One: const affine
-- statement:
--   The One construction uses the const affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceB.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceB.lean#L13-L34

import Definitions.hex_ed.hex_3c.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceA
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_5b.hex_1e.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.One
open AlgebraicGeometry CategoryTheory Filter Topology Metric TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem SheetDecomposition.One.const_affine {K A : Type} [Field K] [CommRing A] [Algebra K A] [Algebra K ℂ] [IsDomain (ℂ ⊗[K] A)] (d : ℕ)
    (hs : SmoothOfRelativeDimension d (spMap (algebraMap K A))) [Algebra.FiniteType K A] (F : (Sp ℂ ⟶ Sp A) → ℂ)
    (hF : ∀ (m : ℕ) (T : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ Sp A)), IsOpen T → IsPreconnected T → IsHolTo T y →
      ∀ b ∈ T, ∀ b' ∈ T, F (y b) = F (y b'))
    (x x' : Sp ℂ ⟶ Sp A) (hx : x ≫ spMap (algebraMap K A) = spMap (algebraMap K ℂ))
    (hx' : x' ≫ spMap (algebraMap K A) = spMap (algebraMap K ℂ)) : F x = F x' := by sorry
