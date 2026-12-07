-- Prove2me | Theorems.hex_08.hex_06.Thm_GlobalTheory_FockJetBound_jetOp_le
-- name    : GlobalTheory.FockJetBound.jetOp_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:45.340908+00:00
-- url     : https://prove2.me/theorems/0806a0b3-3554-55f4-8559-919e3948869b
-- title:
--   Fock Jet Bound: jet Op le
-- statement:
--   The Fock Jet Bound construction uses the jet Op le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstJetOperatorNormCauchyBound.lean#L334-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstJetOperatorNormCauchyBound.lean#L334-L382

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_de.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNat
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBound
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.MvPoly
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (sharp)
open GlobalTheory.JetPoint (expL expR)
noncomputable section
open GlobalTheory GlobalTheory.FockJetBound
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.FockJetBound.jetOp_le (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (n : ι → ℕ) (hV : JetInVV ℂ lam lam' n)
    (J : (DVar ι a b →₀ ℕ) → ℂ) {M T : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ m, m.degree = ∑ τ, ∑ i, (lam' τ).natW i → ‖J m‖ ^ 2 ≤ M) (h1 : 1 ≤ T) (ha : (a : ℝ) ≤ T) (hb : (b : ℝ) ≤ T)
    (hd : 1 + ((∑ τ, ∑ i, (lam τ).natW i : ℕ) : ℝ) ≤ T) (hd' : ((∑ τ, ∑ i, (lam' τ).natW i : ℕ) : ℝ) ≤ T)
    (v : VV ℂ lam) :
    fockNormSq ((jetOp lam lam' J n v : VV ℂ lam') : Pol ℂ ι b) / ∏ τ, eNorm (lam' τ) ≤
      M * T ^ (5 * (∑ τ, ∑ i, (lam' τ).natW i) + Fintype.card ι * (a * a) + 3 * ∑ τ, ∑ i, (lam τ).natW i) *
        (fockNormSq (v : Pol ℂ ι a) / ∏ τ, eNorm (lam τ)) := by sorry
