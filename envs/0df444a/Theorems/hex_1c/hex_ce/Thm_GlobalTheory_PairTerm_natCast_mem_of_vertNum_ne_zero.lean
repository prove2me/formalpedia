-- Prove2me | Theorems.hex_1c.hex_ce.Thm_GlobalTheory_PairTerm_natCast_mem_of_vertNum_ne_zero
-- name    : GlobalTheory.PairTerm.natCast_mem_of_vertNum_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:53:07.737854+00:00
-- url     : https://prove2.me/theorems/1cce47f1-a08e-537a-8ce5-cdb669172eaa
-- title:
--   Pair Term: nat Cast mem of vert Num ne zero
-- statement:
--   The Pair Term construction uses the nat Cast mem of vert Num ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalNumberSumOverPlaces.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalNumberSumOverPlaces.lean#L39-L51

import Mathlib
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_08.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open GlobalTheory.PairTerm
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.PairTerm.natCast_mem_of_vertNum_ne_zero (p : ℕ) [Fact p.Prime] (V : Cover Y) (n : ℕ) (N : Fin n → HermLB V.p)
    (y : V.X) (h : vertNum p V n N y ≠ 0) : ((p : ℕ) : 𝓞 F) ∈ (V.p y).asIdeal := by sorry
