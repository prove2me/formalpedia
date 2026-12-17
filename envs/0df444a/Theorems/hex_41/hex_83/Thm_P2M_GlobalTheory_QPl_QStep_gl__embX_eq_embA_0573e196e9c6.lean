-- Prove2me | Theorems.hex_41.hex_83.Thm_P2M_GlobalTheory_QPl_QStep_gl__embX_eq_embA_0573e196e9c6
-- name    : P2M_GlobalTheory_QPl_QStep_gl__embX_eq_embA_0573e196e9c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:39:53.695917+00:00
-- url     : https://prove2.me/theorems/41833a3b-7d78-5bdc-8c64-5681ec86f6c9
-- title:
--   P2 M Global Theory QPl QStep gl  emb X eq emb A 0573e196e9c6: P2 M Global Theory QPl QStep gl  emb X eq emb A 0573e196e9c6
-- statement:
--   The P2 M Global Theory QPl QStep gl  emb X eq emb A 0573e196e9c6 construction uses the P2 M Global Theory QPl QStep gl  emb X eq emb A 0573e196e9c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsBesselEmbeddingEqLastGLRootExchange.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsBesselEmbeddingEqLastGLRootExchange.lean#L22-L26

import Mathlib
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemTranslate
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsBiSmooth
import Definitions.hex_b3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslationInvariant
import Definitions.hex_60.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValue
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_9c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumLocalModelFormula
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_31.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralMulRightN
import Definitions.hex_1b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBesselEmbeddingEqLastGLRootExchange
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.QStep

theorem P2M_GlobalTheory_QPl_QStep_gl__embX_eq_embA_0573e196e9c6 : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (σ : ℕ) (S : Dbl2 ψ σ) (Q : QStep S) (g : GL Q.n₂ Q.k), ∃ a₀ : GA D S.B'.A, GlobalTheory.MixPer.embA S.B'.d S.B'.o a₀ = Q.gl₂ (embX (Q.c + 1) g) ∧ (ofSplit Q.q).IsLoc Q.F.F₂ a₀ g := by sorry

alias «GlobalTheory».«QPl».«QStep».«gl₂_embX_eq_embA» := P2M_GlobalTheory_QPl_QStep_gl__embX_eq_embA_0573e196e9c6
