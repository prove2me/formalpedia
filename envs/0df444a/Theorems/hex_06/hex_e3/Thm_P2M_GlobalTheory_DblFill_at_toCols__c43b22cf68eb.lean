-- Prove2me | Theorems.hex_06.hex_e3.Thm_P2M_GlobalTheory_DblFill_at_toCols__c43b22cf68eb
-- name    : P2M_GlobalTheory_DblFill_at_toCols__c43b22cf68eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:19:23.579484+00:00
-- url     : https://prove2.me/theorems/06e30d1b-536a-54d0-87be-a5033532fc93
-- title:
--   P2 M Global Theory Dbl Fill at to Cols  c43b22cf68eb: P2 M Global Theory Dbl Fill at to Cols  c43b22cf68eb
-- statement:
--   The P2 M Global Theory Dbl Fill at to Cols  c43b22cf68eb construction uses the P2 M Global Theory Dbl Fill at to Cols  c43b22cf68eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledLatticeLocalImageFullAtInertPlace.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledLatticeLocalImageFullAtInertPlace.lean#L38-L43

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromColsMemLatDbl
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledLatticeLocalImageFullAtInertPlace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.DblVacEigen
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.DblFill

theorem P2M_GlobalTheory_DblFill_at_toCols__c43b22cf68eb {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n d : ℕ}
    {v : Pl F} {z : Matrix (Fin n) (Fin d ⊕ Fin d) (AE F E)} (hz : At (evFin F v) z) : At (evFin F v) z.toCols₁ := by sorry

alias «GlobalTheory».«DblFill».«at_toCols₁» := P2M_GlobalTheory_DblFill_at_toCols__c43b22cf68eb
