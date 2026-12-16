-- Prove2me | Theorems.hex_36.hex_c0.Thm_GlobalTheory_ChartOrder_comb_evalZ
-- name    : GlobalTheory.ChartOrder.comb_evalZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:41:01.135109+00:00
-- url     : https://prove2.me/theorems/36c0e2e8-b59a-589f-8552-b843aeb4412b
-- title:
--   Chart Order: comb eval Z
-- statement:
--   The Chart Order construction uses the comb eval Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationRefinedFan.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationRefinedFan.lean#L15-L21

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormNonlocalDvrStatement
import Definitions.hex_03.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRefinedFan
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ChartOrder

theorem GlobalTheory.ChartOrder.comb_evalZ {E : Type} [Field E] [NumberField E] (φs : InvFun ℤ) (φ : InvFun (𝓞 E)) (d : ℕ) {X : Type}
    [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (be : LinearMap.BilinForm ℤ X) :
    (comb d (resInt (𝓞 E) φs) 0 φ).evalZ be = d * (resInt (𝓞 E) φs).evalZ be := by sorry
