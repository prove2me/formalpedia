-- Prove2me | Theorems.hex_3e.hex_16.Thm_GlobalTheory_UPel_HT_ES_KerFin_exists_local_idempotents
-- name    : GlobalTheory.UPel.HT.ES.KerFin.exists_local_idempotents
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:53:28.101936+00:00
-- url     : https://prove2.me/theorems/3e16b0d5-f5fd-5a0e-875b-f4308385ef9a
-- title:
--   Ker Fin: exists local idempotents
-- statement:
--   The Ker Fin construction uses the exists local idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L215-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L215-L266

import Mathlib
import Definitions.hex_60.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcPowRight
import Definitions.hex_41.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqOfPointsOfGerm
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionExtOfApplyEq
import Definitions.hex_91.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealFactorIff
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPowLe
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomEqOfCompEqId
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFixLine
import Definitions.hex_99.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapMemMaximalIdealIff
import Definitions.hex_8d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyOfDegreeIntActionHarrisTaylor
import Definitions.hex_a2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroup
import Definitions.hex_d4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKernelsPIsogeniesHarrisTaylorCharP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerFin
open GlobalTheory.HTLieFix

theorem GlobalTheory.UPel.HT.ES.KerFin.exists_local_idempotents {B : Type} [CommRing B] (c : B) [Finite (B ⧸ Ideal.span {c})] :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → B), (∑ i, e i) - 1 ∈ Ideal.span {c} ∧
      (∀ i, (1 - e i) * e i ∈ Ideal.span {c}) ∧
      ∀ i (P Q : Ideal B), P.IsPrime → Q.IsPrime → c ∈ P → c ∈ Q → e i ∉ P → e i ∉ Q → P = Q := by sorry
