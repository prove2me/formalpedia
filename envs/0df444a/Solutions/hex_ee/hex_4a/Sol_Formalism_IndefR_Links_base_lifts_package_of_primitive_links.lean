-- Prove2me | solution 1 for Formalism.IndefR.Links.base_lifts_package_of_primitive_links
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:49:31.50249+00:00
-- url     : https://prove2.me/submissions/9e3322f2-dea4-4270-b2e5-deb472007ea0

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
import Definitions.hex_70.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsSumOfMemISup
import Definitions.hex_f9.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Theorems.hex_b2.hex_57.Thm_Formalism_IndefR_Links_RealDat3_conv_of
import Theorems.hex_e2.hex_b9.Thm_Formalism_IndefR_Links_RealDat3_kFormR_of
import Theorems.hex_7f.hex_c6.Thm_Formalism_IndefR_Links_RealDat3_kFormL_of
import Theorems.hex_30.hex_a6.Thm_Formalism_IndefR_Links_RealDat3_jIsoR_of
import Theorems.hex_7b.hex_ab.Thm_Formalism_IndefR_Links_RealDat3_jIsoL_of
import Theorems.hex_aa.hex_1d.Thm_Formalism_IndefR_Links_RealDat3_kForm_of
import Theorems.hex_cc.hex_c1.Thm_Formalism_IndefR_Links_RealDat3_ewNorm
import Theorems.hex_1f.hex_a9.Thm_Formalism_IndefR_Links_RealDat3_height_change_of_D0
import Theorems.hex_71.hex_32.Thm_Formalism_IndefR_Links_RealDat3_thmAop_of
import Theorems.hex_2e.hex_24.Thm_Formalism_IndefR_Links_RealDat3_thmBop_of
import Theorems.hex_6b.hex_30.Thm_Formalism_IndefR_Links_complex_data_conditions_base_level_of_primitive_links
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_3c.hex_14.Thm_Formalism_IndefR_Cx_heckeRB_of
import Theorems.hex_e5.hex_5e.Thm_Formalism_IndefR_Cx_heckeRC_of
import Theorems.hex_6a.hex_64.Thm_Formalism_IndefR_Cx_heckeWB_of
import Theorems.hex_b5.hex_19.Thm_Formalism_IndefR_Links_EvTie_evTie_of_ok
import Theorems.hex_15.hex_6d.Thm_Formalism_IndefR_U2_unitary_two_package
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.IndefR.Links
theorem _root_.solution {s : ℕ} (hOk : A3.fam3.Ok3 s) (hsep : A3.fam3.TypesSep3) {R : RealDat3 D A3 Ks} {F : Face3 D A3}
    {sEE : (R.toCx3 F).EE →ₗ⋆[ℂ] (F.fc (R.toCx3 F).zs).Sp.HH} {H : HkDat3 A3} {C CH : ℝ} (hC : R.WeakCharacterisation F)
    (hP : CovolumeOntoIsometryConditions R F sEE H C CH) :
    PrimitiveStatementsBaseLiftsOnly A3 F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc (R.toCx3 F) s (U2.eigensystemChoice A3 (R.toCx3 F) F.P0 F.ψ0 F.P1 F.ψ1 hP.hecke.2.choose) (F.eV (R.toCx3 F).zs) sEE C CH hP.hecke.1.choose
      hP.hecke.2.choose (R.gEx F) (R.gWx F) (R.convOf F H) where
  kFormR := RealDat3.kFormR_of hC.base.models
  kFormL := RealDat3.kFormL_of hC.base.models
  jIsoR := RealDat3.jIsoR_of hC.base.models
  jIsoL := RealDat3.jIsoL_of hC.base.models
  npTie := ⟨rfl, rfl⟩
  ok := hOk
  sep := hsep
  heckeR := hP.heckeR
  heckeL := hP.heckeL
  thetaR := hP.hecke.1.choose_spec
  thetaL := hP.hecke.2.choose_spec
  gUnit := hP.gUnit.1
  gEquiv := hP.gEquiv.1
  lev0 := hP.levE.1
  lev1 := hP.levE.2
  h2P := hP.h2P
  gUnitL := hP.gUnit.2
  gEquivL := hP.gEquiv.2
  lower_level_lift_type := hP.levW
  inBlock := hP.block
  rowTest := hP.rowTest
  liftTest := hP.liftTest
  eig0 := (U2.unitary_two_package A3 (R.toCx3 F) s F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc hP.hecke.2.choose (R.gWx F) hOk
    (RealDat3.kFormR_of hC.base.models) (RealDat3.kFormL_of hC.base.models) (RealDat3.jIsoR_of hC.base.models)
    (RealDat3.jIsoL_of hC.base.models) hP.rowTest hP.liftTest hP.heckeL hP.hecke.2.choose_spec hP.gUnit.2 hP.gEquiv.2 hP.levW
    hP.sumW (hP.liftOnto _ hP.hecke.2.choose_spec)).1
  typ0 := (U2.unitary_two_package A3 (R.toCx3 F) s F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc hP.hecke.2.choose (R.gWx F) hOk
    (RealDat3.kFormR_of hC.base.models) (RealDat3.kFormL_of hC.base.models) (RealDat3.jIsoR_of hC.base.models)
    (RealDat3.jIsoL_of hC.base.models) hP.rowTest hP.liftTest hP.heckeL hP.hecke.2.choose_spec hP.gUnit.2 hP.gEquiv.2 hP.levW
    hP.sumW (hP.liftOnto _ hP.hecke.2.choose_spec)).2
  pos := hP.pos
  h0 := RealDat3.height_change_of_D0 hC.tup
  w1 := hP.w1
  h4pos := ⟨fun _ => hP.posScal.1, hP.posScal.2, RealDat.nP_pos⟩
  thmBop := RealDat3.thmBop_of hP.thmB
  partsE := hP.sumE
  kForm := RealDat3.kForm_of hP.unif false
  mLat := hP.mLat
  ewNorm := RealDat3.ewNorm false
  thmAop := RealDat3.thmAop_of hC.phase hP.thmA false
  partsW := hP.sumW
  base_lift_test := hP.liftTestB
  galD := hP.scalConj
  dimParts := hP.dimParts
  l3 := hP.covol
  on := hP.onto
  l6 := hP.lamLow
  evTie := EvTie.evTie_of_ok hOk F _
  seeIso := hP.seeIso
  miStar := hP.miStar
  conv := RealDat3.conv_of hC H
  heckeRB := heckeRB_of (complex_data_conditions_base_level_of_primitive_links hOk hsep hC hP.toPrimRows3) _
  heckeWB := heckeWB_of (complex_data_conditions_base_level_of_primitive_links hOk hsep hC hP.toPrimRows3) _
  heckeRC := heckeRC_of (complex_data_conditions_base_level_of_primitive_links hOk hsep hC hP.toPrimRows3) _
  fun0 := hP.fun0
end Formalism.IndefR.Links
