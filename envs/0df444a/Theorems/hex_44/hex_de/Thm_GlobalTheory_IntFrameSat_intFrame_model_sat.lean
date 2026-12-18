-- Prove2me | Theorems.hex_44.hex_de.Thm_GlobalTheory_IntFrameSat_intFrame_model_sat
-- name    : GlobalTheory.IntFrameSat.intFrame_model_sat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T21:57:10.642418+00:00
-- url     : https://prove2.me/theorems/44dedc75-e643-5f3b-8fd0-982879c95e67
-- title:
--   Int Frame Sat: int Frame model sat
-- statement:
--   The Int Frame Sat construction uses the int Frame model sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPointComplexTangentVector.lean#L68-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPointComplexTangentVector.lean#L68-L141

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_8d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianMapModelOfIntegralFramedPoint
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFrameChangeDiagonalUnitsIntegralFrame
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_cf.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointComplexTangentVector
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.LieMet
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntFrameSat
set_option maxHeartbeats 1000000

theorem GlobalTheory.IntFrameSat.intFrame_model_sat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (xV : Sp T.V ⟶ Z.X), letI := io.toAlgebra; spMap (algebraMap T.V T.Fr) ≫ xV = AllWt.ptF y.1 ≫ Z.jQ ≫ genι Z → ∀ τ : E →+* ℂ, ∃ v : Fin (Dw.mult τ) → (Sp (DualNumber T.V) ⟶ Z.t.G.left), (∀ i, IsTanAtG Z.t xV (v i)) ∧ (∀ i, ∃ w : Sp (DualNumber T.Fr) ⟶ Z.oF.t.G.left, w ≫ Z.oF.t.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) ≫ AllWt.ptF y.1 ∧ w ≫ Z.m0.toSABMap.φ = y.1.u τ i ∧ w ≫ Z.m.φ = spMap (dualMap (algebraMap T.V T.Fr)) ≫ v i) ∧ ∀ (cf : Fin (Dw.mult τ) → T.Fr) (u : Sp (DualNumber T.V) ⟶ Z.t.G.left), IsTanAtG Z.t xV u → IsCombAtG Z.t (spMap (algebraMap T.V T.Fr) ≫ xV) (fun i => spMap (dualMap (algebraMap T.V T.Fr)) ≫ v i) cf (spMap (dualMap (algebraMap T.V T.Fr)) ≫ u) → ∀ i, ∃ a : T.V, algebraMap T.V T.Fr a = cf i := by sorry
