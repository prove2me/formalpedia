-- Prove2me | Theorems.hex_05.hex_26.Thm_P2M_FubiniStudyChowHeightFormula__Fs_stMain_e6326401deef
-- name    : P2M_FubiniStudyChowHeightFormula__Fs_stMain_e6326401deef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:51.361966+00:00
-- url     : https://prove2.me/theorems/052689ef-91a1-56e8-aa82-6812a0333dbd
-- title:
--   P2 M Fubini Study Chow Height Formula  Fs st Main e6326401deef: P2 M Fubini Study Chow Height Formula  Fs st Main e6326401deef
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Fs st Main e6326401deef construction uses the P2 M Fubini Study Chow Height Formula  Fs st Main e6326401deef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L92-L95

import Mathlib
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
import Definitions.hex_f7.hex_d8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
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
open GroundTheory.Heights₂.Heights

theorem P2M_FubiniStudyChowHeightFormula__Fs_stMain_e6326401deef : StMain := by sorry

alias «FubiniStudyChowHeightFormula₂».«Fs».«stMain» := P2M_FubiniStudyChowHeightFormula__Fs_stMain_e6326401deef
