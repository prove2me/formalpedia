-- Prove2me | solution 1 for GlobalTheory.LatStabScalar.om_locPart_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:01:16.144531+00:00
-- url     : https://prove2.me/submissions/f9e02a1e-aa90-467c-a036-cf1e40f99fbb

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Theorems.hex_65.hex_a3.Thm_GlobalTheory_LatStabScalar_keeps_inv
import Theorems.hex_14.hex_32.Thm_GlobalTheory_LatStabScalar_inStabAt_locPart
import Theorems.hex_e2.hex_75.Thm_GlobalTheory_LatStabScalar_detIdl_locPart
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_LocalLatStab_actO_mem
import Theorems.hex_e5.hex_c9.Thm_GlobalTheory_RowVacScalar_detIdl_val
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_VacStabFixed_om_split_halves
import Theorems.hex_ca.hex_c7.Thm_GlobalTheory_VacStab_suppPl_locPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section
open GlobalTheory GlobalTheory.LatStabScalar
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
variable {D : D7}
namespace GlobalTheory.LatStabScalar
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hΛS : IsSelfDualC S ΛS) (hΛT : IsSelfDualC T ΛT) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hvac : IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
      fun _ => True) f) {w : Pl D.host.E} (hw : Formalism.L2.NTheta.IsIdemAt (GlobalTheory.RowVacScalar.idemAt w) w)
    {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε)
    (hb : GlobalTheory.RowVacScalar.idemAt w + cA D (GlobalTheory.RowVacScalar.idemAt w) = algebraMap (AF D.host.F) (AE D) ε)
    {g : GA D S}
    (hgk : ∀ y, y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt S g).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E)))
    {h : GA D T}
    (hhk : ∀ y, y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt T h).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E))) :
    om (GlobalTheory.VacStab.locPart S v g, GlobalTheory.VacStab.locPart T v h) f =
      ((splitFacO χS χT (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) S g)
        (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) T h) : Circle) : ℂ) • f := by
  have he := hw.1
  have s1 : algebraMap (AF D.host.F) (AE D) ε * GlobalTheory.RowVacScalar.idemAt w = GlobalTheory.RowVacScalar.idemAt w := by
    rw [← hb]; linear_combination he.1 + he.2.1
  have ka := (inStabAt_locPart (L := ΛS) hgk v).2.2
  have kb := (inStabAt_locPart (L := ΛT) hhk v).2.2
  have hx : IsDetAt (GlobalTheory.RowVacScalar.idemAt w) S (GlobalTheory.VacStab.locPart S v g)
      (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) S g) := by
    unfold IsDetAt
    rw [← detIdl_locPart he.1 hε s1, GlobalTheory.RowVacScalar.detIdl_val he.1]
  have hy : IsDetAt (GlobalTheory.RowVacScalar.idemAt w) T (GlobalTheory.VacStab.locPart T v h)
      (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) T h) := by
    unfold IsDetAt
    rw [← detIdl_locPart he.1 hε s1, GlobalTheory.RowVacScalar.detIdl_val he.1]
  have sa : SuppAt (GlobalTheory.RowVacScalar.idemAt w) S (GlobalTheory.VacStab.locPart S v g) := fun i j => by
    have := GlobalTheory.VacStab.suppPl_locPart S hε g i j
    rw [hb]; exact this
  have sb : SuppAt (GlobalTheory.RowVacScalar.idemAt w) T (GlobalTheory.VacStab.locPart T v h) := fun i j => by
    have := GlobalTheory.VacStab.suppPl_locPart T hε h i j
    rw [hb]; exact this
  have hL : ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      actO S T (GlobalTheory.VacStab.locPart S v g) (GlobalTheory.VacStab.locPart T v h) u ∈
        latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) ∧
      actO S T (GlobalTheory.VacStab.locPart S v g)⁻¹ (GlobalTheory.VacStab.locPart T v h)⁻¹ u ∈
        latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) := fun u hu =>
    ⟨GlobalTheory.LocalLatStab.actO_mem S T _ _ _ _ _ (fun y hy => (ka y).1 hy) (fun y hy => (kb y).1 hy) u hu,
      GlobalTheory.LocalLatStab.actO_mem S T _ _ _ _ _ (fun y hy => (keeps_inv ka y).1 hy) (fun y hy => (keeps_inv kb y).1 hy) u hu⟩
  have v1 : ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      IsHalf (GlobalTheory.RowVacScalar.idemAt w) u → heisO ψ S T u f = f := fun u hu hh => hvac.2 _ he u hu hh
  have v2 : ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      IsHalf (cA D (GlobalTheory.RowVacScalar.idemAt w)) u → heisO ψ S T u f = f := fun u hu hh =>
    hvac.2 _ (GlobalTheory.SplitScalar.isSplitIdem_conj he) u hu hh
  exact GlobalTheory.VacStabFixed.om_split_halves hW hΛS hΛT he sa sb hL hx hy hf v1 v2
end GlobalTheory.LatStabScalar
