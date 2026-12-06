-- Prove2me | Theorems.hex_17.hex_5e.Thm_GlobalTheory_Mem_CyclotomicFieldContainment_oTied_of_ksExact
-- name    : GlobalTheory.Mem.CyclotomicFieldContainment.oTied_of_ksExact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:04:31.092676+00:00
-- url     : https://prove2.me/theorems/175ebd5d-751c-5e2d-ba0a-8bd3a583c5ef
-- title:
--   Cyclotomic Field Containment: o Tied of ks Exact
-- statement:
--   The Cyclotomic Field Containment construction uses the o Tied of ks Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCardCodeWordStagesFiniteGroupEq.lean#L140-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCardCodeWordStagesFiniteGroupEq.lean#L140-L162

import Mathlib
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_5c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmallFieldClassFieldPiecesStatement
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardCodeWordStagesFiniteGroupEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.CyclotomicFieldContainment
variable (ι : Qb →+* ℂ)
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Mem.CyclotomicFieldContainment.oTied_of_ksExact : GlobalArtinReciprocity → WeberRayFieldSt → ∀ (X : Stages) (f : Fr X.B.toPre)
    (δ : FieldDat X.B.toPre), X.B.KsExact δ f → ∀ T : HostTied X.toD7, ∃ O : OTied X.toD7 T (Fr.at X f),
      O.pieces.rcf = qb T.fr.ι δ.ray ∧ O.pieces.MDel = qb T.fr.ι δ.M' := by sorry
