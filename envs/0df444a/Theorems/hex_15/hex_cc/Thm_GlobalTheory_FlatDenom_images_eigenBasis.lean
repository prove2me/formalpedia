-- Prove2me | Theorems.hex_15.hex_cc.Thm_GlobalTheory_FlatDenom_images_eigenBasis
-- name    : GlobalTheory.FlatDenom.images_eigenBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:23:29.187491+00:00
-- url     : https://prove2.me/theorems/15cc92b0-01ec-5d94-b27d-dfd52f9480d8
-- title:
--   Flat Denom: images eigen Basis
-- statement:
--   The Flat Denom construction uses the images eigen Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrPtOfClosedPoint.lean#L305-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrPtOfClosedPoint.lean#L305-L390

import Mathlib
import Definitions.hex_fe.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimmersionFst
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelDomainOverInclusion
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointModelOverDvr
import Definitions.hex_a0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMapCompatible
import Definitions.hex_2d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSectionCompatibility
import Definitions.hex_cc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOverHeightOne
import Definitions.hex_30.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropertyOfCodimOneLocalUnits
import Definitions.hex_bf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitOfDvrUnit
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Definitions.hex_aa.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMulExpandAlt
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrPtOfClosedPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_fc.hex_a8.Thm_GlobalTheory_ModelFrameCompare_images_eigenBasis
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom
open GlobalTheory.ModelFrameCompare MonObj
set_option maxHeartbeats 1000000

theorem GlobalTheory.FlatDenom.images_eigenBasis {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} (Y : Model Xo c (algebraMap (𝓞 c.F) c.F))
    (σ : E →+* ℂ) (T : CDVR) (io : c.F →+* T.Fr) (y₀ : IntFr Xo c T io) (xV : Sp T.V ⟶ Y.X)
    (yy : Sp T.Fr ⟶ Xo.XF c) (hxV : yy ≫ Y.j = spMap (algebraMap T.V T.Fr) ≫ xV)
    (hpt : letI := io.toAlgebra; GlobalTheory.AllWt.ptF y₀.1 = yy) :
    ∃ v : Fin (Dw.mult σ) → (Sp (DualNumber T.V) ⟶ Y.t.G.left), (∀ j, IsTanAtG Y.t xV (v j)) ∧
      (∀ u : Sp (DualNumber T.V) ⟶ Y.t.G.left, IsTanAtG Y.t xV u →
        (∀ (a : 𝓞 E) (z : T.V), algebraMap T.V T.Fr z = io (embK c σ a) →
          u ≫ (Y.t.act.act a).left = spMap (epsMul z) ≫ u) →
        ∃ cf : Fin (Dw.mult σ) → T.V, IsCombAtG Y.t xV v cf u) ∧
      ∀ (cf : Fin (Dw.mult σ) → T.V) (u : Sp (DualNumber T.V) ⟶ Y.t.G.left)
        (w : Sp (DualNumber T.Fr) ⟶ Y.oF.t.G.left), IsCombAtG Y.t xV v cf u →
        w ≫ Y.m.φ = spMap (dualMap (algebraMap T.V T.Fr)) ≫ u →
        (letI := io.toAlgebra; IsCombAt y₀.1.x (y₀.1.u σ) (fun j => algebraMap T.V T.Fr (cf j))
          (w ≫ Y.m0.toSABMap.φ)) := by sorry
