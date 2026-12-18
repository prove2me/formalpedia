-- Prove2me | solution 1 for GlobalTheory.CMPlaceCurve.sz_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:22.784+00:00
-- url     : https://prove2.me/submissions/71a0be05-2386-446f-b642-946231a1464e

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JInvariantIntegralStatement
import Definitions.hex_d3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassModelGoodReductionStatement
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCurveAbelianSchemeModelStatement
import Definitions.hex_0b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCurveGoodReductionModel
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c0.hex_1e.Thm_GlobalTheory_IsBig_of_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMPlaceCurve
namespace GlobalTheory.CMPlaceCurve
theorem _root_.solution {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]} {y : ℂ} {n : ℕ} (hn : 0 < n)
    (h : Sz l lam 0 (y ^ n)) : Sz l lam 0 y := by
  obtain ⟨hy, hn'⟩ := h
  have ha : IsAlgebraic ℚ y := IsAlgebraic.of_pow hn (mem_algebraicClosure_iff.1 hy)
  have hy' : y ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.2 ha
  refine ⟨hy', ?_⟩
  rw [Real.rpow_zero] at hn' ⊢
  have e : (⟨y ^ n, hy⟩ : algebraicClosure ℚ ℂ) = (⟨y, hy'⟩ : algebraicClosure ℚ ℂ) ^ n := rfl
  rw [e, map_pow, norm_pow] at hn'
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 hn'
end GlobalTheory.CMPlaceCurve
