-- Prove2me | Theorems.hex_1f.hex_1d.Thm_P2M_GlobalTheory_Per_TiedIndep_comm_smul__832078009f9b
-- name    : P2M_GlobalTheory_Per_TiedIndep_comm_smul__832078009f9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:03.456505+00:00
-- url     : https://prove2.me/theorems/1f1d1bbd-d6a1-5cea-92b7-5a4a13f225a5
-- title:
--   P2 M Global Theory Per Tied Indep comm smul  832078009f9b: P2 M Global Theory Per Tied Indep comm smul  832078009f9b
-- statement:
--   The P2 M Global Theory Per Tied Indep comm smul  832078009f9b construction uses the P2 M Global Theory Per Tied Indep comm smul  832078009f9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndepOfFracInv.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndepOfFracInv.lean#L34-L38

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0Statement
import Definitions.hex_77.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndepOfFracInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.TiedIndep
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_GlobalTheory_Per_TiedIndep_comm_smul__832078009f9b (c : K₀) (w : B ⊗[Qp] V) :
    TensorProduct.comm Qp B V (c • w) =
      mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c (TensorProduct.comm Qp B V w) := by sorry

alias «GlobalTheory».«Per».«TiedIndep».«comm_smul₀» := P2M_GlobalTheory_Per_TiedIndep_comm_smul__832078009f9b
