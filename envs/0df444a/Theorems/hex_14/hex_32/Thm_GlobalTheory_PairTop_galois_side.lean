-- Prove2me | Theorems.hex_14.hex_32.Thm_GlobalTheory_PairTop_galois_side
-- name    : GlobalTheory.PairTop.galois_side
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:54:32.010399+00:00
-- url     : https://prove2.me/theorems/14329ad2-adcd-5c15-bd50-4ae0499fa7ba
-- title:
--   Pair Top: galois side
-- statement:
--   The Pair Top construction uses the galois side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitEdgeClassKummerDlogCongruence.lean#L333-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitEdgeClassKummerDlogCongruence.lean#L333-L419

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PairTop
open GlobalTheory.K4 GlobalTheory.KEdge GlobalTheory.NeedB

theorem GlobalTheory.PairTop.galois_side {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] (T : GlobalTheory.K5.Tower p Ωl) (L n : ℕ)
    {F K Ω' : Type} [Field F] [Field K] [Field Ω'] [Algebra F K] [Algebra F Ω'] [Algebra K Ω'] [IsScalarTower F K Ω']
    [IsAlgClosure K Ω'] [Normal F K] (E : Ω' →+* Ωl) (ζ α β : Ω') (hζ : E ζ = T.ζ n)
    (hfix : ∀ g ∈ Ggeo p Ωl ⊓ Gn T L, ∀ k : K, g (E (algebraMap K Ω' k)) = E (algebraMap K Ω' k))
    (hα0 : E α ≠ 0) (hβ0 : E β ≠ 0) (xl yl : Gal p Ωl → ZMod (p ^ n))
    (hxl : IsKum T n (Gn T L) (E α) xl) (hyl : IsKum T n (Gn T L) (E β) yl)
    (x y : (Ω' ≃ₐ[F] Ω') →* Multiplicative (ZMod (p ^ n)))
    (hx : ∀ t, (x t).toAdd = kum (K := F) (N := p ^ n) ζ α t) (hy : ∀ t, (y t).toAdd = kum (K := F) (N := p ^ n) ζ β t)
    (η : (Ω' ≃ₐ[F] Ω') → ZMod (p ^ n)) (hη : CobOn (geo F K Ω') x y η)
    (hlc : IsLocallyConstant (fun t : geo F K Ω' => η t)) :
    ∃ ηl : Gal p Ωl → ZMod (p ^ n),
      (∀ g ∈ (Ggeo p Ωl ⊓ Gn T L), ∀ h ∈ (Ggeo p Ωl ⊓ Gn T L), xl g * yl h = ηl h - ηl (g * h) + ηl g) ∧
      (∀ g ∈ (Ggeo p Ωl ⊓ Gn T L), ∃ S : Finset Ωl, ∀ h ∈ (Ggeo p Ωl ⊓ Gn T L), (∀ z ∈ S, h z = g z) → ηl h = ηl g) ∧
      ∀ g0 ∈ Gn T L, (∀ f : F, g0 (E (algebraMap F Ω' f)) = E (algebraMap F Ω' f)) →
      ∀ σ : Ω' ≃ₐ[F] Ω', (∀ k k' : K, g0 (E (algebraMap K Ω' k)) = E (algebraMap K Ω' k') →
        σ (algebraMap K Ω' k) = algebraMap K Ω' k') →
      ∀ (w : K) (θ : Ω'), w ≠ 0 → θ ^ (p ^ n) = algebraMap K Ω' w →
        (∀ g ∈ geo F K Ω', kum (K := F) (N := p ^ n) ζ θ g = edge x y η σ g) →
        IsKum T n (Ggeo p Ωl ⊓ Gn T L) (E θ) (fun h => ηl (g0 * h * g0⁻¹) - ηl h - xl h * yl g0 + xl g0 * yl h) := by sorry
