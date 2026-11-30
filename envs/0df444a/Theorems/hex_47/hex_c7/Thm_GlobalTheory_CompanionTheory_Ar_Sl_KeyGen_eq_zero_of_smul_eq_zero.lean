-- Prove2me | Theorems.hex_47.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyGen_eq_zero_of_smul_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.eq_zero_of_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:07.410027+00:00
-- url     : https://prove2.me/theorems/47c747e9-14c8-4a2e-be88-32fee2020783
-- title:
--   Key Gen: eq zero of smul eq zero
-- statement:
--   The Key Gen construction uses the eq zero of smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EqZeroOfSmulEqZero.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EqZeroOfSmulEqZero.lean#L78-L89

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
variable {R : Type} [CommRing R] {Y : Scheme.{0}}
variable {p : Y ⟶ Sp R} {M : LB Y}

theorem GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.eq_zero_of_smul_eq_zero [IsDomain R] [Flat p] {a : R} (ha : a ≠ 0) {s : SecMod p M}
    (h : a • s = 0) : s = 0 := by sorry
