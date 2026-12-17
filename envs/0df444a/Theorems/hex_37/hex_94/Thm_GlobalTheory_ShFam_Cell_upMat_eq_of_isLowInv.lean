-- Prove2me | Theorems.hex_37.hex_94.Thm_GlobalTheory_ShFam_Cell_upMat_eq_of_isLowInv
-- name    : GlobalTheory.ShFam.Cell.upMat_eq_of_isLowInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:02:48.400518+00:00
-- url     : https://prove2.me/theorems/37945ff9-7fc2-511a-8268-4d6a31eda985
-- title:
--   Cell: up Mat eq of is Low Inv
-- statement:
--   The Cell construction uses the up Mat eq of is Low Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsLowInv.lean#L78-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsLowInv.lean#L78-L112

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {R : Type} [CommRing R] {m : ℕ}

theorem GlobalTheory.ShFam.Cell.upMat_eq_of_isLowInv {L L' : Matrix (Fin m) (Fin m) R} {a a' : Above m → R} (hL : IsLowInv L)
    (hL' : IsLowInv L') (e : L * upMat a = L' * upMat a') : a = a' := by sorry
