-- Prove2me | solution 1 for Formalism.BasicNotions.MemberForms.KL_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T18:55:47.568053+00:00
-- url     : https://prove2.me/submissions/757d88d5-4942-416a-b9dd-e394e384ae50

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_99.hex_bd.Def_Formalism_LocalRingCardinality_DataKernels
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Theorems.hex_d5.hex_fc.Thm_Formalism_BasicNotions_descend_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.MemberForms
attribute [instance] MemberForms.lvAcg MemberForms.lvMod MemberForms.lkAcg MemberForms.lkMod
  MemberForms.clsPFin MemberForms.stabPGrp MemberForms.stabPFin
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)
namespace Formalism.BasicNotions.MemberForms
theorem _root_.solution (i : ℕ) (h : M.KRat i) (x : (M.lat i).V) :
    M.emb (i + 1) (M.KL i h x) = C.K i (M.emb i x) :=
  descend_spec (M.emb i) (M.emb (i + 1)) (M.emb_inj (i + 1)) (C.Klin i) h x
end Formalism.BasicNotions.MemberForms
