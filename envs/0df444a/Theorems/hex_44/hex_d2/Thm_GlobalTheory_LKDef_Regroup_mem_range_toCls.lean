-- Prove2me | Theorems.hex_44.hex_d2.Thm_GlobalTheory_LKDef_Regroup_mem_range_toCls
-- name    : GlobalTheory.LKDef.Regroup.mem_range_toCls
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:04.429718+00:00
-- url     : https://prove2.me/theorems/44d2b4f9-b263-5aa1-9a85-0963d8280f5a
-- title:
--   Regroup: mem range to Cls
-- statement:
--   The Regroup construction uses the mem range to Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L123-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L123-L153

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable (G)
variable {G}

theorem GlobalTheory.LKDef.Regroup.mem_range_toCls
    (hpos : ∀ (B : DForm G) (y : G.Cˣ) (s : ℚ), (y : G.C) * B.β * sh G y = algebraMap ℚ G.C s * B.β → 0 < s)
    (d : DCls G) (hd : Irreducible (Quot.out d).pol) : d ∈ Set.range (toCls G) := by sorry
