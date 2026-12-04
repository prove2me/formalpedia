-- Prove2me | Theorems.hex_24.hex_2b.Thm_GlobalTheory_Mem_DiagSp_planeVec_planeVec
-- name    : GlobalTheory.Mem.DiagSp.planeVec_planeVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:36:02.961653+00:00
-- url     : https://prove2.me/theorems/242b2af2-d195-581c-b4e7-64295cda5ff9
-- title:
--   Diag Sp: plane Vec plane Vec
-- statement:
--   The Diag Sp construction uses the plane Vec plane Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpacesNormHasFrame.lean#L32-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpacesNormHasFrame.lean#L32-L51

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_07.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpacesNormHasFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DiagSp
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Mem.DiagSp.planeVec_planeVec (N n h p : ℕ) (hN : n + 2 * h ≤ N) (hp : p = n + h) (a b c d : E) (i j : Fin h) :
    diagForm N (cut N p) (planeVec N n h hN a b i) (planeVec N n h hN c d j) =
      if i = j then star a * c - star b * d else 0 := by sorry
