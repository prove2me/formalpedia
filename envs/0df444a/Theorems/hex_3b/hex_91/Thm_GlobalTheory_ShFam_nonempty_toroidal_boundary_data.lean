-- Prove2me | Theorems.hex_3b.hex_91.Thm_GlobalTheory_ShFam_nonempty_toroidal_boundary_data
-- name    : GlobalTheory.ShFam.nonempty_toroidal_boundary_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T01:06:34.327235+00:00
-- url     : https://prove2.me/theorems/3b9117b5-48c9-5d61-9f16-b1a68af7739c
-- title:
--   Sh Fam: nonempty toroidal boundary data
-- statement:
--   The Sh Fam construction uses the nonempty toroidal boundary data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyToroidalBoundaryDataOfSnc.lean#L26-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyToroidalBoundaryDataOfSnc.lean#L26-L66

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromSpecStalkMemZeroLocusIff
import Definitions.hex_2c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcLogNormBoundedByKaehlerStatement
import Definitions.hex_fa.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjInvariantDivisorNormStatement
import Definitions.hex_4b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleKaehlerFormsStatement
import Definitions.hex_0b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleLieMetricStatement
import Definitions.hex_ab.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSnc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam

theorem GlobalTheory.ShFam.nonempty_toroidal_boundary_data (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F)
    (Z : Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)]
    (hsnc : ReciprocityTheory.AnForm.R.FinalTheorems.Snc (genBdIdeal Z)) : Nonempty (OddPrimesWithRootsOfUnity Z) := by sorry
