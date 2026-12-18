-- Prove2me | Theorems.hex_14.hex_00.Thm_GlobalTheory_RelabDRVdm_antisymm_C_mul
-- name    : GlobalTheory.RelabDRVdm.antisymm_C_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:43:39.197635+00:00
-- url     : https://prove2.me/theorems/1400df09-a552-5e34-8059-783d1b1e6561
-- title:
--   Relab DRVdm: antisymm C mul
-- statement:
--   The Relab DRVdm construction uses the antisymm C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L194-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L194-L199

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDRVdm
open Classical
variable {D : D7} (O : Setup D)

theorem GlobalTheory.RelabDRVdm.antisymm_C_mul (k : ℝ) (Q : MvPolynomial (GlobalTheory.ShFam.Pad.Letter O.S.Dw) ℝ) :
    GlobalTheory.GoodMetric.antisymm (C k * Q) = C k * GlobalTheory.GoodMetric.antisymm Q := by sorry
