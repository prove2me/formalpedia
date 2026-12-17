-- Prove2me | Theorems.hex_14.hex_27.Thm_GlobalTheory_LogPole_map_diagUnit
-- name    : GlobalTheory.LogPole.map_diagUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:09:00.110094+00:00
-- url     : https://prove2.me/theorems/142789a9-4f44-51f9-aa38-6c4e49a78392
-- title:
--   Log Pole: map diag Unit
-- statement:
--   The Log Pole construction uses the map diag Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerCanonicalDivisor.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerCanonicalDivisor.lean#L110-L120

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_49.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKodairaSpencerIdentificationOffBoundary
import Definitions.hex_7a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogKSSymPairBasisStatement
import Definitions.hex_82.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieEigenBasisNearBoundaryFlagSpacePointStatement
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellChartFrameEigenbasisStatement
import Definitions.hex_55.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleBigCellCoordinatesFlagSpaceStatement
import Definitions.hex_d1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesLogVectorFieldsDeterminantStatement
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopFormFrameBaseCoordinatesAddVariablesEtaleStatement
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedEquationPullbackEtaleOverAffineSpaceStatement
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerComparisonStatement
import Definitions.hex_a6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellFramedPointsTriangularFrameChangeStatement
import Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalTangentFrameJacobianDetOneStatement
import Definitions.hex_dc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerDetEqConstMulHorizontalStatement
import Definitions.hex_bc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerCanonicalDivisor
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogPole
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.LogPole.map_diagUnit {R K : Type} [CommRing R] [Field K] (φ : R →+* K)
    (L : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) R) (h : ∀ σ i, IsUnit (L σ i i)) (t : Ix Dw → Kˣ)
    (ht : ∀ σ i, (t (some ⟨σ, i⟩) : K) * φ (L σ i i) = 1) :
    (∏ ix, t ix ^ AllWt.exOf Dw (FlagTan.kap Dw) 0 ix).val = φ (diagUnit L h).val := by sorry
