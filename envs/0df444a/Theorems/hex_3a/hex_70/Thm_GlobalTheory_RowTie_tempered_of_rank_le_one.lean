-- Prove2me | Theorems.hex_3a.hex_70.Thm_GlobalTheory_RowTie_tempered_of_rank_le_one
-- name    : GlobalTheory.RowTie.tempered_of_rank_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:01.586601+00:00
-- url     : https://prove2.me/theorems/3a70791d-1499-5475-9940-7f05b01408a4
-- title:
--   Row Tie: tempered of rank le one
-- statement:
--   The Row Tie construction uses the tempered of rank le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedOfRankOneUnitary.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedOfRankOneUnitary.lean#L12-L24

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfLpDimLeOneOfUnitEigenvaluesStatement
import Definitions.hex_b3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie
open GlobalTheory.WeilDeligne

theorem GlobalTheory.RowTie.tempered_of_rank_le_one (D : D7) (T : WDTie D.nd D.naut) (h1 : RankOneUnitary T)
    (a : ℕ) (π : D.naut.CG a) (ha : a ≤ 1) (w : PlE D.host) : D.naut.tempered (D.naut.locG π w) := by sorry
