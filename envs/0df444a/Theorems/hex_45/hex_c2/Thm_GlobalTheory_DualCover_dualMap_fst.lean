-- Prove2me | Theorems.hex_45.hex_c2.Thm_GlobalTheory_DualCover_dualMap_fst
-- name    : GlobalTheory.DualCover.dualMap_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:50:56.665394+00:00
-- url     : https://prove2.me/theorems/45c2e6f7-7e3c-5891-bf11-d5f8077195c0
-- title:
--   Dual Cover: dual Map fst
-- statement:
--   The Dual Cover construction uses the dual Map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineGaloisCoverDualNumberEpi.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineGaloisCoverDualNumberEpi.lean#L24-L25

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackDescentAlongGaloisCover
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_fd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineGaloisCoverDualNumberEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.DualCover
variable {A B : Type} [CommRing A] [CommRing B]

theorem GlobalTheory.DualCover.dualMap_fst (g : A →+* B) (x : DualNumber A) : (dualMap g x).fst = g x.fst := by sorry
