-- Prove2me | Theorems.hex_09.hex_d9.Thm_GlobalTheory_LgSubst_coeff_pow_eq_zero_of_degree_lt
-- name    : GlobalTheory.LgSubst.coeff_pow_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:44:16.325554+00:00
-- url     : https://prove2.me/theorems/09d9ca9c-c3d5-413d-84ee-9ef219c564b4
-- title:
--   Lg Subst: coeff pow eq zero of degree lt
-- statement:
--   The Lg Subst construction uses the coeff pow eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowEqZeroOfDegreeLt.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowEqZeroOfDegreeLt.lean#L7-L14

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.LgSubst

theorem GlobalTheory.LgSubst.coeff_pow_eq_zero_of_degree_lt {M : ℕ} {C : Type} [CommRing C]
    (f : MvPowerSeries (Fin M) C) (hf : constantCoeff f = 0) (m : ℕ) (α : Fin M →₀ ℕ)
    (h : α.degree < m) : coeff α (f ^ m) = 0 := by sorry
