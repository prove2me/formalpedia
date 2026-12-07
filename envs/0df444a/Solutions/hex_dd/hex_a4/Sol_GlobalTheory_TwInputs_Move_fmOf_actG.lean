-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.fmOf_actG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:49:15.596053+00:00
-- url     : https://prove2.me/submissions/b62448b3-6046-499f-b834-25a6e1b9c2a7

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Theorems.hex_76.hex_9c.Thm_GlobalTheory_TwInputs_Move_fmOf_baseChange
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R R' : Ranks} {H : Host R} {H' : Host R'} {what₂ : Rows.Data R} {rows' : Rows.Data R'}
  [NumberField what₂.LL] [StarRing what₂.LL] [NumberField rows'.LL] [StarRing rows'.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {LL0' : IntermediateField ℚ rows'.LL} {N : NData R H what₂} {N' : NData R' H' rows'}
  {tw : NTw R H what₂ LL0 N} {tw' : NTw R' H' rows' LL0' N'}
variable {S : NX.RatDat tw} {S' : NX.RatDat tw'} {ι : what₂.LL →+* rows'.LL} {e : ↥LL0' ≃+* ↥LL0} {i : tw.Tw} {i' : tw'.Tw}
  {b : Bool} {κ : tw.O i ≃+* tw'.O i'} {eK : S.Ks ≃+* S'.Ks} {γ : S.G ≃* S'.G} {j j' : ℕ}
variable (s : Scal ι e i i' b κ) (q : KsIso ι eK γ (S.A j) (S'.A j'))
namespace GlobalTheory.TwInputs.Move
theorem _root_.solution (hst : NX.RhoStab S j) (hχ : NX.ChiInLL0 S j) (hst' : NX.RhoStab S' j') (hχ' : NX.ChiInLL0 S' j')
    (g : G0g N) (g' : G0g N') (hg : S'.eG.symm g' = γ (S.eG.symm g)) (x : NX.Fm S i j b) :
    fmOf s q (NX.actG S i j b hst hχ g x) = NX.actG S' i' j' b hst' hχ' g' (fmOf s q x) := by
  change fmOf s q ((show FractionRing (tw.O i) from (NX.readLL0 S i b (NX.chiL S j hχ (S.eG.symm g)))⁻¹) •
      (show NX.Fm S i j b from Module.End.baseChangeHom S.Ks (NX.KB S i b) (NX.FmK S j) (NX.rhoKG S j hst (S.eG.symm g)) x)) =
    (show FractionRing (tw'.O i') from (NX.readLL0 S' i' b (NX.chiL S' j' hχ' (S'.eG.symm g')))⁻¹) •
      (show NX.Fm S' i' j' b from
        Module.End.baseChangeHom S'.Ks (NX.KB S' i' b) (NX.FmK S' j') (NX.rhoKG S' j' hst' (S'.eG.symm g')) (fmOf s q x))
  rw [fmOf_smul, hg]
  refine congrArg₂ (· • ·) ?_ (fmOf_baseChange s q _ _ (fun y => Subtype.ext ((q.rho _ y _).1 rfl).symm) x)
  exact (map_inv₀ (fracEquiv κ) _).trans (congrArg _ (s.read' (q.chi _)))
end GlobalTheory.TwInputs.Move
