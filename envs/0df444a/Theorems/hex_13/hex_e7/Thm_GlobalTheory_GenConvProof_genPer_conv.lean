-- Prove2me | Theorems.hex_13.hex_e7.Thm_GlobalTheory_GenConvProof_genPer_conv
-- name    : GlobalTheory.GenConvProof.genPer_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:25:54.851242+00:00
-- url     : https://prove2.me/theorems/13e77d36-5b11-511d-9e78-85b65273503e
-- title:
--   Gen Conv Proof: gen Per conv
-- statement:
--   The Gen Conv Proof construction uses the gen Per conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InvContCast.lean#L26-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InvContCast.lean#L26-L68

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_20.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvContCast
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GenConvProof
variable {D : D7}

theorem GlobalTheory.GenConvProof.genPer_conv : Big fun {D} _ _ _ _ _ _ _ _ _ _ _ ch => ∀ t a, ch.S.SumOK t (ch.Phi a) →
    ∀ β ∈ ch.S.supp t (ch.Phi a), ∀ M : Vol ch.G, IsTermVol t ch.S.toGridChoice (ch.Phi a) β M →
      ∀ τ, ch.S.IsExpansion t (ch.Phi a) β τ → ∀ d ∈ τ.support, ∀ y Q ξ η, GenConv ch t a M d y Q ξ η := by sorry
