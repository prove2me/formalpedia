-- Prove2me | Theorems.hex_0b.hex_39.Thm_GlobalTheory_Mem_R3_DefLatBC_mem_nabLat_iff
-- name    : GlobalTheory.Mem.R3.DefLatBC.mem_nabLat_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:05:24.233414+00:00
-- url     : https://prove2.me/theorems/0b396fa0-1bd2-5ea7-9920-0e8f94c270d5
-- title:
--   Def Lat BC: mem nab Lat iff
-- statement:
--   The Def Lat BC construction uses the mem nab Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsOfSemilinear.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsOfSemilinear.lean#L26-L28

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_98.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)

theorem GlobalTheory.Mem.R3.DefLatBC.mem_nabLat_iff (x : Fin S.dim → K) :
    x ∈ S.nabLat ↔ ∀ c, (S.basis.equivFun.symm x : S.Cl → S.V) c ∈ S.Nab c := by sorry
