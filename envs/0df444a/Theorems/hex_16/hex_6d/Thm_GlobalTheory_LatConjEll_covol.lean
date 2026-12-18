-- Prove2me | Theorems.hex_16.hex_6d.Thm_GlobalTheory_LatConjEll_covol
-- name    : GlobalTheory.LatConjEll.covol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:15:28.491777+00:00
-- url     : https://prove2.me/theorems/166d1ea2-1c02-5081-8bf0-dfc267c1064d
-- title:
--   Lat Conj Ell: covol
-- statement:
--   The Lat Conj Ell construction uses the covol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueConjugationOfEllipticCMTheorems.lean#L55-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueConjugationOfEllipticCMTheorems.lean#L55-L113

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordInEqOfJet
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModule
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDerivClassInvarianceOfHeckeStatement
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeWeightTwoContinuationOfFunctionalEquationStatement
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinExpansionOfLipschitzHeckeZetaStatement
import Definitions.hex_87.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LipschitzFormulaTotallyRealPoissonStatement
import Definitions.hex_47.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorsCMFieldOfSiegelKlingenDelStatement
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinValueDerivativesViaJetsStatement
import Definitions.hex_6c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportModularFamilyGL2ZModWeierstrassStatement
import Definitions.hex_78.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassTorsionConjTransportStatement
import Definitions.hex_97.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjQExpansionFamilyDiagOneUnitStatement
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFamilyWeierstrassTwistStatement
import Definitions.hex_a5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassEisensteinNonholomorphicIdentityStatement
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivCmTypeRealEmbeddings
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitZetaAct
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulMatSmulOneIff
import Definitions.hex_cc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistHasLevel
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Definitions.hex_35.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOneIffIsIntegral
import Definitions.hex_94.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveRat
import Definitions.hex_df.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueConjugationOfEllipticCMTheorems
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open NumberField IsDedekindDomain UpperHalfPlane GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.HilbFam GlobalTheory.QFam GlobalTheory.WpFam
open GlobalTheory.LatJet (EisExp FR)
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD cWt risingFactor DerivFormula lamInf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsLatOf IsInvIdealOf nrm)
open GlobalTheory.ToricTransport (coordIn)
open ReciprocityTheory.ChartRestriction.L1 (IsTauOf)
open scoped Classical nonZeroDivisors MatrixGroups
open GlobalTheory GlobalTheory.LatConjEll

theorem GlobalTheory.LatConjEll.covol {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (𝔞 : FractionalIdeal (𝓞 K)⁰ K) (θ₀ θ₁ : K) (c : ℚ) (τ₀ τ₁ : ℍ)
    (hc : 0 < c) (h0 : ι θ₀ = τ₀) (h1 : ι θ₁ = τ₁)
    (hO : ∀ x : K, x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ↔ ∃ a b : ℤ, x = (a : K) * θ₀ + b)
    (ha : ∀ x : K, x ∈ 𝔞 ↔ ∃ a b : ℤ, x = (c : K) * ((a : K) * θ₁ + (b : K))) :
    (c : ℝ) ^ 2 * τ₁.im = nrm 𝔞 * τ₀.im := by sorry
