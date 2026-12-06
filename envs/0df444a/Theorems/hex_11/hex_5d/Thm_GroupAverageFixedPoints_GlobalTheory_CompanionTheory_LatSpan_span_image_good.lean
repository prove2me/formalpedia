-- Prove2me | Theorems.hex_11.hex_5d.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_span_image_good
-- name    : GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.span_image_good
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:46:59.629645+00:00
-- url     : https://prove2.me/theorems/115dea54-9767-5397-b1d6-fe8b5583816b
-- title:
--   Lat Span: span image good
-- statement:
--   The Lat Span construction uses the span image good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L169-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L169-L242

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
variable {LL O K K'' Fm WL Γ : Type} [Field LL] [CharZero LL] [AddCommGroup WL] [Module LL WL]
  [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Field K''] [Algebra O K''] [Algebra K K''] [IsScalarTower O K K'']
  [AddCommGroup Fm] [Module K Fm] [Module O Fm] [IsScalarTower O K Fm] [Group Γ] [Fintype Γ]

theorem GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.span_image_good (σ : LL →+* K'') (f : WL →ₛₗ[σ] K'' ⊗[O] Fm) (hinj : Function.Injective f)
    (hspan : Submodule.span K'' (Set.range f) = ⊤)
    (aF : Γ →* Module.End K Fm) (aL : Γ → Module.End LL WL)
    (hc : ∀ g x, f (aL g x) = ext O K'' (aF g) (f x))
    (P : Subgroup Γ) [Fintype P] (tL : P →* LLˣ) (tF : P →* Kˣ)
    (ht : ∀ u, σ ((tL u : LLˣ) : LL) = algebraMap K K'' ((tF u : Kˣ) : K))
    (cL : Γ → LL) (cF : Γ → K) (hcf : ∀ g, σ (cL g) = algebraMap K K'' (cF g))
    (hE : grp aF cF * grp aF cF = grp aF cF) (hcom : ∀ u : P, aF (u : Γ) * grp aF cF = grp aF cF * aF (u : Γ))
    (V : Submodule K Fm)
    (hV : ∀ x, x ∈ V ↔ ∃ y, (∀ u : P, aF (u : Γ) y = ((tF u : Kˣ) : K) • y) ∧ grp aF cF y = x)
    (Wg : Submodule LL WL)
    (hW : ∀ x, x ∈ Wg ↔ (∀ u : P, aL (u : Γ) x = ((tL u : LLˣ) : LL) • x) ∧
      x ∈ LinearMap.range (∑ g, cL g • aL g)) :
    Submodule.span K'' (f '' (Wg : Set WL)) = (V.restrictScalars O).baseChange K'' := by sorry
