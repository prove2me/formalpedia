-- Prove2me | Theorems.hex_07.hex_11.Thm_P2M_FubiniStudyChowHeightFormula__Fs_ptIdeal_eq_23f1b4c927e2
-- name    : P2M_FubiniStudyChowHeightFormula__Fs_ptIdeal_eq_23f1b4c927e2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:00.1184+00:00
-- url     : https://prove2.me/theorems/0711a6c0-1bdc-5e27-af9f-6bcceac32317
-- title:
--   P2 M Fubini Study Chow Height Formula  Fs pt Ideal eq 23f1b4c927e2: P2 M Fubini Study Chow Height Formula  Fs pt Ideal eq 23f1b4c927e2
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Fs pt Ideal eq 23f1b4c927e2 construction uses the P2 M Fubini Study Chow Height Formula  Fs pt Ideal eq 23f1b4c927e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L44-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L44-L89

import Mathlib
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
import Definitions.hex_f7.hex_d8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_9d.hex_8d.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_ptIdeal_eq_92d561661b6c
import Theorems.hex_8f.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticOffDiagonalBounds_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ProjSpace ChowFormHeightComparison₂.CF
attribute [local instance] MvPolynomial.gradedAlgebra
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Fs
variable (R : Type) [CommRing R] (N : ℕ)

theorem P2M_FubiniStudyChowHeightFormula__Fs_ptIdeal_eq_23f1b4c927e2 (z : PSpace R N) :
    ptIdeal (PSpace.str R N) (coord R N) z =
      (z : ProjectiveSpectrum (homogeneousSubmodule (Fin (N + 1)) R)).asHomogeneousIdeal.toIdeal := by sorry

alias «FubiniStudyChowHeightFormula₂».«Fs».«ptIdeal_eq» := P2M_FubiniStudyChowHeightFormula__Fs_ptIdeal_eq_23f1b4c927e2
