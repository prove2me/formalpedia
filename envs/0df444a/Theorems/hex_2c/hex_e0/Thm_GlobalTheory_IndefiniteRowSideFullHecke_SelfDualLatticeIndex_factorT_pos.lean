-- Prove2me | Theorems.hex_2c.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeIndex_factorT_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.factorT_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:30.633188+00:00
-- url     : https://prove2.me/theorems/2ce0b791-5bff-57fa-b51c-70991836e7bd
-- title:
--   Self Dual Lattice Index: factor T pos
-- statement:
--   The Self Dual Lattice Index construction uses the factor T pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SelfDualLatticeIndex.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SelfDualLatticeIndex.lean#L45-L52

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.factorT_pos (D : D7) (u : D.what₂.Word) :
    0 < (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f := by sorry
