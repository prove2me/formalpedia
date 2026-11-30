-- Prove2me | Theorems.hex_28.hex_47.Thm_GlobalTheory_PBFg_inv_lineSp
-- name    : GlobalTheory.PBFg.inv_lineSp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:44:20.887267+00:00
-- url     : https://prove2.me/theorems/2847f81e-fe7a-5b13-96f7-8931cca77ebc
-- title:
--   PBFg: inv line Sp
-- statement:
--   The PBFg construction uses the inv line Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBundleFormulaOfDiscreteSpaces.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBundleFormulaOfDiscreteSpaces.lean#L22-L22

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsStrictlyLE
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Definitions.hex_ab.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfDiscreteSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.PBFg
open GlobalTheory.EtC

theorem GlobalTheory.PBFg.inv_lineSp (q : ℕ) : Inv q (lineSp q) := by sorry
