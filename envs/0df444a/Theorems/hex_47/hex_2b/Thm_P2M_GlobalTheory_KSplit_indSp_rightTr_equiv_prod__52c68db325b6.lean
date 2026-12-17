-- Prove2me | Theorems.hex_47.hex_2b.Thm_P2M_GlobalTheory_KSplit_indSp_rightTr_equiv_prod__52c68db325b6
-- name    : P2M_GlobalTheory_KSplit_indSp_rightTr_equiv_prod__52c68db325b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:24:15.348954+00:00
-- url     : https://prove2.me/theorems/472ba22e-1e89-5f8c-8100-eb6cf6e1e151
-- title:
--   P2 M Global Theory KSplit ind Sp right Tr equiv prod  52c68db325b6: P2 M Global Theory KSplit ind Sp right Tr equiv prod  52c68db325b6
-- statement:
--   The P2 M Global Theory KSplit ind Sp right Tr equiv prod  52c68db325b6 construction uses the P2 M Global Theory KSplit ind Sp right Tr equiv prod  52c68db325b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepExistsRightTranslation.lean#L111-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepExistsRightTranslation.lean#L111-L120

import Mathlib
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_df.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIsoStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepExistsRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped GlobalTheory.IndLineGL
noncomputable section
open GlobalTheory.RankFibre
open GlobalTheory GlobalTheory.KSplit

theorem P2M_GlobalTheory_KSplit_indSp_rightTr_equiv_prod__52c68db325b6 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ)
    (α β : kˣ →* ℂˣ), IsSmoothChar α → IsSmoothChar β →
    ∃ ρ : Representation ℂ (GL (Fin (a + a')) k) (GlobalTheory.KSplit.indSp a a' α β),
      (∀ g f x, ((ρ g f : GlobalTheory.KSplit.indSp a a' α β) : GL (Fin (a + a')) k → ℂ) x = (f : GL (Fin (a + a')) k → ℂ) (x * g)) ∧
      IsSmooth ρ ∧ Nonempty (ρ.Equiv (prod₂ (detRep (Fin a) α) (detRep (Fin a') β))) := by sorry

alias «GlobalTheory».«KSplit».«indSp_rightTr_equiv_prod₂» := P2M_GlobalTheory_KSplit_indSp_rightTr_equiv_prod__52c68db325b6
