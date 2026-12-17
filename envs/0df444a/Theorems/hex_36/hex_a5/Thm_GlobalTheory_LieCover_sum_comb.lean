-- Prove2me | Theorems.hex_36.hex_a5.Thm_GlobalTheory_LieCover_sum_comb
-- name    : GlobalTheory.LieCover.sum_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:54:15.86351+00:00
-- url     : https://prove2.me/theorems/36a5022a-e0c1-594f-ab4d-784da00e206d
-- title:
--   Lie Cover: sum comb
-- statement:
--   The Lie Cover construction uses the sum comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisIntegralChange.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisIntegralChange.lean#L34-L37

import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_6b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentModuleLocallyFreeStatement
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointOfLocalCoverStatement
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegralChange
import Theorems.hex_93.hex_7e.Thm_GlobalTheory_KeyBasis_sum_comb
import Theorems.hex_1c.hex_3c.Thm_GlobalTheory_UU_ExpLin_sum_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option autoImplicit false
noncomputable section
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieCover

theorem GlobalTheory.LieCover.sum_comb {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] {n m : ℕ} (x : Fin m → k) (Y : Fin m → Fin n → k) (u : Fin n → M) :
    ∑ q, (∑ s, x s • Y s) q • u q = ∑ s, x s • ∑ q, Y s q • u q := by sorry
