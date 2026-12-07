-- Prove2me | Theorems.hex_26.hex_e3.Thm_GlobalTheory_SchrLocConst_locCo_smul
-- name    : GlobalTheory.SchrLocConst.locCo_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:03.329145+00:00
-- url     : https://prove2.me/theorems/26e359ac-6bdf-5ca4-8358-e17a02184dbd
-- title:
--   Schr Loc Const: loc Co smul
-- statement:
--   The Schr Loc Const construction uses the loc Co smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L53-L56

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.SchrLocConst
open scoped GlobalTheory.VacAny

theorem GlobalTheory.SchrLocConst.locCo_smul {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module (AF F) V]
    {Bf : V → V → AF F} {κ : Type} [Fintype κ] (co : Darboux Bf κ) (v : Pl F) (a : AF F) (w : V) :
    GlobalTheory.LatVac.locCo co v (a • w) = evFin F v a • GlobalTheory.LatVac.locCo co v w := by sorry
