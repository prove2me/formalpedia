-- Prove2me | Theorems.hex_20.hex_6f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeLevel_indexKU_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.indexKU_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:51.567445+00:00
-- url     : https://prove2.me/theorems/206f3a3f-836f-5355-b033-19c7a50e697f
-- title:
--   Self Dual Lattice Level: index KU iff
-- statement:
--   The Self Dual Lattice Level construction uses the index KU iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualLatticeLevel.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualLatticeLevel.lean#L27-L28

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Definitions.hex_c8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.indexKU_iff : SelfDualStabiliserIndex.IndexKU ↔ SelfDualLatticeIndex.StabiliserLevelIndexFormula := by sorry
