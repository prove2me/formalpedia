-- Prove2me | Theorems.hex_32.hex_35.Thm_GlobalTheory_GO_SpIdx_eq_top
-- name    : GlobalTheory.GO.SpIdx.eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:56:42.720022+00:00
-- url     : https://prove2.me/theorems/3235c06f-ce08-52bf-8300-0a2039049abf
-- title:
--   Sp Idx: eq top
-- statement:
--   The Sp Idx construction uses the eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L98-L102

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD
open GlobalTheory.GO.SpIdx
variable {β : ℕ → Type} {n m i : ℕ}

theorem GlobalTheory.GO.SpIdx.eq_top (hm : n + 1 < m) (h : i = m) (b : SpIdx β n m i) : b = .top h := by sorry
