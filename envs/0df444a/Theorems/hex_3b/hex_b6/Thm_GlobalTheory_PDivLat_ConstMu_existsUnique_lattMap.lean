-- Prove2me | Theorems.hex_3b.hex_b6.Thm_GlobalTheory_PDivLat_ConstMu_existsUnique_lattMap
-- name    : GlobalTheory.PDivLat.ConstMu.existsUnique_lattMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:26.800755+00:00
-- url     : https://prove2.me/theorems/3bb6c06c-cda6-5633-8893-c463a21df6d2
-- title:
--   Const Mu: exists Unique latt Map
-- statement:
--   The Const Mu construction uses the exists Unique latt Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueMuPInfinityHodgeTateLatticeMap.lean#L31-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueMuPInfinityHodgeTateLatticeMap.lean#L31-L84

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfHodgeTateLatticeConstQpModZpEquivStatement
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeMuPInfinityFreeRankOneStatement
import Definitions.hex_b5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinfStatement
import Definitions.hex_f3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueMuPInfinityHodgeTateLatticeMap
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.PDivLat GlobalTheory.PDivLat.ConstMu

theorem GlobalTheory.PDivLat.ConstMu.existsUnique_lattMap : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ g : latt (PDivGroup.mu p O) →ₗ[Ainf p O] latt (const p O), (∀ m m' : latt (PDivGroup.mu p O), (∀ t, m'.1 t = WittVector.frobenius (m.1 t)) → ∀ t, (g m').1 t = WittVector.frobenius ((g m).1 t)) → ∃! f : const p O ⟶ PDivGroup.mu p O, lattMap f = g := by sorry
