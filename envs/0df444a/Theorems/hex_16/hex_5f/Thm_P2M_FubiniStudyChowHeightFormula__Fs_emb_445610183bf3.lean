-- Prove2me | Theorems.hex_16.hex_5f.Thm_P2M_FubiniStudyChowHeightFormula__Fs_emb_445610183bf3
-- name    : P2M_FubiniStudyChowHeightFormula__Fs_emb_445610183bf3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:25.893565+00:00
-- url     : https://prove2.me/theorems/165ff351-04c0-5d1f-80ea-793afcc2529d
-- title:
--   P2 M Fubini Study Chow Height Formula  Fs emb 445610183bf3: P2 M Fubini Study Chow Height Formula  Fs emb 445610183bf3
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Fs emb 445610183bf3 construction uses the P2 M Fubini Study Chow Height Formula  Fs emb 445610183bf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L27-L42

import Mathlib
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
import Definitions.hex_f7.hex_d8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_d4.hex_1b.Thm_P2M_ChowFormHeightComparison__CF_ModelEmbedding_emb_be56e30a2be6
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

theorem P2M_FubiniStudyChowHeightFormula__Fs_emb_445610183bf3 : Emb (PSpace.str R N) (coord R N) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Fs».«emb» := P2M_FubiniStudyChowHeightFormula__Fs_emb_445610183bf3
