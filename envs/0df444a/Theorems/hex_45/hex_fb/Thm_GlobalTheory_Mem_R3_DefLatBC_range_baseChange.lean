-- Prove2me | Theorems.hex_45.hex_fb.Thm_GlobalTheory_Mem_R3_DefLatBC_range_baseChange
-- name    : GlobalTheory.Mem.R3.DefLatBC.range_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:22.078345+00:00
-- url     : https://prove2.me/theorems/45fb8555-6ccb-5ad1-a1a6-fb75cbd4ed2d
-- title:
--   Def Lat BC: range base Change
-- statement:
--   The Def Lat BC construction uses the range base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L167-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L167-L175

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']

theorem GlobalTheory.Mem.R3.DefLatBC.range_baseChange (φ : K →+* K') {n n' d d' : ℕ} (C : Matrix (Fin n') (Fin n) K') (hC : Function.Surjective C.mulVec)
    (A : Matrix (Fin d') (Fin d) K')
    (L : Matrix (Fin d) (Fin n) K) (L' : Matrix (Fin d') (Fin n') K') (hL : L' * C = A * L.map φ) :
    LinearMap.range L'.mulVecLin = Submodule.span K' ((fun x : Fin d → K => A *ᵥ (fun k => φ (x k))) ''
        (LinearMap.range L.mulVecLin : Set (Fin d → K))) := by sorry
