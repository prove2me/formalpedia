-- Prove2me | Theorems.hex_08.hex_11.Thm_GlobalTheory_PDivGroup_finrank_fibre_omega_add
-- name    : GlobalTheory.PDivGroup.finrank_fibre_omega_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:21:50.737346+00:00
-- url     : https://prove2.me/theorems/0811a04c-d888-5986-9c6f-25c48ecb6ad5
-- title:
--   PDiv Group: finrank fibre omega add
-- statement:
--   The PDiv Group construction uses the finrank fibre omega add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L48-L55

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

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
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} {R : Type} [CommRing R]
variable [Fact p.Prime]

theorem GlobalTheory.PDivGroup.finrank_fibre_omega_add (hW : GlobalTheory.Published.BarsottiTateDieudonne.WittModule)
    (G : PDivGroup p R) (hp : (p : R) = 0) (K : Type) [Field K] [Algebra R K] :
    Module.finrank K (K ⊗[R] G.omega) + Module.finrank K (K ⊗[R] G.dual.omega) = G.height := by sorry
