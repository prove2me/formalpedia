-- Prove2me | Theorems.hex_36.hex_f0.Thm_GlobalTheory_PerfdLat_FirstLattice_isSMulRegular_of_isReflexive
-- name    : GlobalTheory.PerfdLat.FirstLattice.isSMulRegular_of_isReflexive
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:09.95788+00:00
-- url     : https://prove2.me/theorems/36f0e43f-fc51-59c0-a3d2-f95dd4ad8202
-- title:
--   First Lattice: is SMul Regular of is Reflexive
-- statement:
--   The First Lattice construction uses the is SMul Regular of is Reflexive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfIsReflexive.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfIsReflexive.lean#L10-L16

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_bd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjectionStatement
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FirstLattice

theorem GlobalTheory.PerfdLat.FirstLattice.isSMulRegular_of_isReflexive {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.IsReflexive R M]
    {a : R} (ha : IsSMulRegular R a) : IsSMulRegular M a := by sorry
