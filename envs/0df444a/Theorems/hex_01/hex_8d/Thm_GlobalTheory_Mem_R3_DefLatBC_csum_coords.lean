-- Prove2me | Theorems.hex_01.hex_8d.Thm_GlobalTheory_Mem_R3_DefLatBC_csum_coords
-- name    : GlobalTheory.Mem.R3.DefLatBC.csum_coords
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:05:08.904256+00:00
-- url     : https://prove2.me/theorems/018d17cd-434d-5c24-87f2-a4f8c653362e
-- title:
--   Def Lat BC: csum coords
-- statement:
--   The Def Lat BC construction uses the csum coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsOfSemilinear.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsOfSemilinear.lean#L14-L24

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

theorem GlobalTheory.Mem.R3.DefLatBC.csum_coords (u v : Fin S.dim → K) :
    S.csum (S.basis.equivFun.symm u : S.Cl → S.V) (S.basis.equivFun.symm v : S.Cl → S.V) =
      ∑ i, ∑ j, star (u i) * S.H i j * v j := by sorry
