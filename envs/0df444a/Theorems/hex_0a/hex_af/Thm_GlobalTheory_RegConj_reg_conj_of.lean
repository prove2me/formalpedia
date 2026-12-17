-- Prove2me | Theorems.hex_0a.hex_af.Thm_GlobalTheory_RegConj_reg_conj_of
-- name    : GlobalTheory.RegConj.reg_conj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:10.872403+00:00
-- url     : https://prove2.me/theorems/0aafa064-d9b3-55bd-80ac-846296b0dc6a
-- title:
--   Reg Conj: reg conj of
-- statement:
--   The Reg Conj construction uses the reg conj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularMetricConjugationInvariant.lean#L68-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularMetricConjugationInvariant.lean#L68-L90

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RhoCompConj
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariant
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open Filter Topology GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegConj
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.RegConj.reg_conj_of {x : ToroidalCompactificationData s} {Φ : s.Flag} (P : PolDat s Φ (metsOf x Φ) (refMet x Φ)) (k : s.Comp)
    {σ σ' : D.what₂.LL →+* ℂ} (u : D.what₂.Tau → Fin N → ℝ) (t : ℝ) {y : Pts (Φ.C k).Y σ} {y' : Pts (Φ.C k).Y σ'}
    (hy : y'.1 = spMap (starRingEnd ℂ) ≫ y.1) : P.reg k σ' u t y' = P.reg k σ u t y := by sorry
