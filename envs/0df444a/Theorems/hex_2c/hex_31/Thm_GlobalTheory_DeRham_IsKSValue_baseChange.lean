-- Prove2me | Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
-- name    : GlobalTheory.DeRham.IsKSValue.baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:24:25.945161+00:00
-- url     : https://prove2.me/theorems/2c31185d-9299-556d-85a3-5f4e81aa8f93
-- title:
--   Is KSValue: base Change
-- statement:
--   The Is KSValue construction uses the base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeOrdVpBaseChangeOfNeBot.lean#L101-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeOrdVpBaseChangeOfNeBot.lean#L101-L160

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Definitions.hex_a2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsChartPull
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.CatCoh GlobalTheory.Published GlobalTheory.Published.AbelianDeRham
variable {R R' : Type} [CommRing R] [CommRing R']
variable [Algebra R R'] {A : Over (Sp R)} [GrpObj A] {B : Over (Sp R')} [GrpObj B] {φ : B.left ⟶ A.left}
  {hφ : IsGrpPullback B A (spMap (algebraMap R R')) φ}
set_option maxHeartbeats 1000000

theorem GlobalTheory.DeRham.IsKSValue.baseChange (P : AbelianDeRham) {A' : Over (Sp (DualNumber R))} [GrpObj A']
    {B' : Over (Sp (DualNumber R'))} [GrpObj B'] {g : ℕ} (hA : IsAbelianScheme A')
    (hg : SmoothOfRelativeDimension g A'.hom) {i : A.left ⟶ A'.left} {j : B.left ⟶ B'.left}
    {h : IsGrpPullback A A' (epsRed R) i} (h' : IsGrpPullback B B' (epsRed R') j) {φ' : B'.left ⟶ A'.left}
    (hφ' : IsGrpPullback B' A' (spMap (dualMap (algebraMap R R'))) φ') (sq : j ≫ φ' = φ ≫ i)
    {f : HdR A} {f' : HdR B} (e : (bcMor hφ).Corr f f') {v : epsR R ⟶ A} {v' : epsR R' ⟶ B}
    (ev : v'.left ≫ φ = spMap (dualMap (algebraMap R R')) ≫ v.left) (hv : IsKSValue h f v) :
    IsKSValue h' f' v' := by sorry
