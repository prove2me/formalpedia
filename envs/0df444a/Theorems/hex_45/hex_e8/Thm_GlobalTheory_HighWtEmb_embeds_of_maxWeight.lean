-- Prove2me | Theorems.hex_45.hex_e8.Thm_GlobalTheory_HighWtEmb_embeds_of_maxWeight
-- name    : GlobalTheory.HighWtEmb.embeds_of_maxWeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:29:37.593015+00:00
-- url     : https://prove2.me/theorems/45e825a1-7abc-52fc-a515-62ac6ba42301
-- title:
--   High Wt Emb: embeds of max Weight
-- statement:
--   The High Wt Emb construction uses the embeds of max Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleSubquotientEmbedsDualWeylReductionMaxWeigh.lean#L24-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleSubquotientEmbedsDualWeylReductionMaxWeigh.lean#L24-L116

import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_f1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjectorStatement
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSmulTopOfDualWeylTensorReductionEqZeroStatement
import Definitions.hex_63.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftDualWeylTensorReductionStatement
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorReductionIntertwinesGroupActionStatement
import Definitions.hex_97.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorReductionWeightProjectorStatement
import Definitions.hex_d2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeylStatement
import Definitions.hex_63.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightFormOnSimpleSubquotientStatement
import Definitions.hex_5c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCoefficientPolySimpleSubquotientStatement
import Definitions.hex_a5.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimpleSubquotientEmbedsDualWeylReductionMaxWeigh
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
open GlobalTheory GlobalTheory.HighWtEmb
set_option maxHeartbeats 1000000

theorem GlobalTheory.HighWtEmb.embeds_of_maxWeight : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℕ → ℕ) (ϖ : O), Irreducible ϖ → (∀ τ, Antitone (res N (lam τ))) → GlobalTheory.HighWt.BaseChange → GlobalTheory.HighWt.CoefIn O N lam → ∀ (Gm : Type) [AddCommGroup Gm] [Module (alg O N lam) Gm], IsSimpleModule (alg O N lam) Gm → SubQ O N lam ϖ Gm → ∀ w : ι → Fin N → ℕ, (∀ τ, Antitone (w τ)) → GlobalTheory.HighWt.JointWt O N lam Gm w → (∀ w' : ι → Fin N → ℕ, GlobalTheory.HighWt.JointWt O N lam Gm w' → GlobalTheory.HighWt.pot N w' ≤ GlobalTheory.HighWt.pot N w) → Embeds O N lam (GlobalTheory.HighWt.extW N w) ϖ Gm := by sorry
