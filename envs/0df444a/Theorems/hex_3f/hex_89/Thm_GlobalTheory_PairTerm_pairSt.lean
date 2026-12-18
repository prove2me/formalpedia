-- Prove2me | Theorems.hex_3f.hex_89.Thm_GlobalTheory_PairTerm_pairSt
-- name    : GlobalTheory.PairTerm.pairSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T07:17:22.756456+00:00
-- url     : https://prove2.me/theorems/3f892749-3480-540c-b27f-e56bd93225e4
-- title:
--   Pair Term: pair St
-- statement:
--   The Pair Term construction uses the pair St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairStatementOfHeightAlteration.lean#L101-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairStatementOfHeightAlteration.lean#L101-L190

import Mathlib
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Definitions.hex_f7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverWithInducedNormsStatement
import Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedByBadPrimesStatement
import Definitions.hex_18.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlacesStatement
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleFamilyValuationPlaces
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlteration
import Theorems.hex_b0.hex_e2.Thm_GlobalTheory_PairMain_pairSt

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open GlobalTheory GlobalTheory.PairTerm
open Classical

theorem GlobalTheory.PairTerm.pairSt : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.PairTerm.PairSt := by sorry
