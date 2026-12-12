-- Prove2me | Theorems.hex_05.hex_85.Thm_P2M_GlobalTheory_Mum_mul_single_apply__ff2250cb4e23
-- name    : P2M_GlobalTheory_Mum_mul_single_apply__ff2250cb4e23
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:32:56.852033+00:00
-- url     : https://prove2.me/theorems/0585e751-d3f9-5f44-8fac-da7674c81d45
-- title:
--   P2 M Global Theory Mum mul single apply  ff2250cb4e23: P2 M Global Theory Mum mul single apply  ff2250cb4e23
-- statement:
--   The P2 M Global Theory Mum mul single apply  ff2250cb4e23 construction uses the P2 M Global Theory Mum mul single apply  ff2250cb4e23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordTensorDataLatticeFactorProps.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordTensorDataLatticeFactorProps.lean#L21-L29

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_4c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataLatticeFactorProps
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem P2M_GlobalTheory_Mum_mul_single_apply__ff2250cb4e23 (M : Matrix (Fin r) (Fin r) ℤ) (i₀ i j : Fin r) :
    (M * Matrix.single i₀ i₀ (1:ℤ)) i j = if j = i₀ then M i i₀ else 0 := by sorry

alias «GlobalTheory».«Mum».«mul_single_apply'» := P2M_GlobalTheory_Mum_mul_single_apply__ff2250cb4e23
