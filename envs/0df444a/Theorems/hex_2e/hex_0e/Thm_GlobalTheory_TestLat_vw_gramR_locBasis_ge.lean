-- Prove2me | Theorems.hex_2e.hex_0e.Thm_GlobalTheory_TestLat_vw_gramR_locBasis_ge
-- name    : GlobalTheory.TestLat.vw_gramR_locBasis_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:29.996309+00:00
-- url     : https://prove2.me/theorems/2e0ef571-dc6a-5348-89ee-98dcedfd5ff2
-- title:
--   Test Lat: vw gram R loc Basis ge
-- statement:
--   The Test Lat construction uses the vw gram R loc Basis ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NegLogLeLcvOfIntegralForm.lean#L18-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NegLogLeLcvOfIntegralForm.lean#L18-L62

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_ce.hex_f3.Def_Formalism_PairingDivisors_PairingDivisorProofs_SumValuationNat
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.TestLat

theorem GlobalTheory.TestLat.vw_gramR_locBasis_ge {K : Type} [Field K] [NumberField K] [StarRing K] {d : ℕ}
    (Γ : Matrix (Fin d) (Fin d) K) (s : ℕ) (hs : 0 < s) (L : Submodule (𝓞 K) (Fin d → K))
    (hint : ∀ x ∈ L, ∀ y ∈ L, (s : K) * (star x ⬝ᵥ Γ *ᵥ y) ∈ (algebraMap (𝓞 K) K).range)
    (w : HeightOneSpectrum (𝓞 K)) (f : Fin d → Fin d → K) (hf : IsLocBasis L w f)
    (hG : gramR Γ f ≠ 0) : 0 ≤ (d : ℤ) * vw w (s : K) + vw w (gramR Γ f) := by sorry
