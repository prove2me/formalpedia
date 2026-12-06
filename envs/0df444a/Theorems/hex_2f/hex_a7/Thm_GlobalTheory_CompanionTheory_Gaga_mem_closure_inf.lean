-- Prove2me | Theorems.hex_2f.hex_a7.Thm_GlobalTheory_CompanionTheory_Gaga_mem_closure_inf
-- name    : GlobalTheory.CompanionTheory.Gaga.mem_closure_inf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:14:28.875461+00:00
-- url     : https://prove2.me/theorems/2fa7cdc4-eb94-584c-99e3-3a8148c6097a
-- title:
--   Gaga: mem closure inf
-- statement:
--   The Gaga construction uses the mem closure inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RegularFunctionPolynomialGrowth.lean#L46-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RegularFunctionPolynomialGrowth.lean#L46-L74

import Mathlib
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Definitions.hex_35.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RegularFunctionPolynomialGrowth
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open CategoryTheory.Limits ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gaga

theorem GlobalTheory.CompanionTheory.Gaga.mem_closure_inf {S Y : Scheme.{0}} [IsAffine S] (p : Y ⟶ S) [IsSeparated p] {V W : Y.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (g : Γ(Y, V ⊓ W)) :
    g ∈ AddSubmonoid.closure {x : Γ(Y, V ⊓ W) | ∃ (a : Γ(Y, V)) (b : Γ(Y, W)),
      x = resG Y inf_le_left a * resG Y inf_le_right b} := by sorry
