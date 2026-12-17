-- Prove2me | Theorems.hex_35.hex_65.Thm_GlobalTheory_StrataBertini_linearIndependent_option_cotangent
-- name    : GlobalTheory.StrataBertini.linearIndependent_option_cotangent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:59:22.303813+00:00
-- url     : https://prove2.me/theorems/3565faff-83bb-5bbe-bd8a-735ce1d9ba1a
-- title:
--   Strata Bertini: linear Independent option cotangent
-- statement:
--   The Strata Bertini construction uses the linear Independent option cotangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniCoordinateStrataEtaleChartCotangent.lean#L53-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniCoordinateStrataEtaleChartCotangent.lean#L53-L80

import Mathlib
import Definitions.hex_ee.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoordinateStratumEtaleChartStatement
import Definitions.hex_b9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentCotangentOfIsTopFormFrameOfVaniStatement
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_5d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangent
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
open GlobalTheory GlobalTheory.StrataBertini
open IsLocalRing

theorem GlobalTheory.StrataBertini.linearIndependent_option_cotangent {S : Type*} [CommRing S] [IsLocalRing S] {J : Type*}
    [Fintype J] (w : Option J → S) (hw : ∀ j, w j ∈ maximalIdeal S)
    (hind : LinearIndependent (ResidueField S)
      (fun j : J => ((maximalIdeal S).toCotangent ⟨w (some j), hw (some j)⟩ : CotangentSpace S)))
    (hnot : w none ∉ maximalIdeal S ^ 2 ⊔ Ideal.span (Set.range (fun j : J => w (some j)))) :
    LinearIndependent (ResidueField S)
      (fun j : Option J => ((maximalIdeal S).toCotangent ⟨w j, hw j⟩ : CotangentSpace S)) := by sorry
