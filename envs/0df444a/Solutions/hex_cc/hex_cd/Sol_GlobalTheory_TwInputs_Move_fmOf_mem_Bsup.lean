-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.fmOf_mem_Bsup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:27:55.538467+00:00
-- url     : https://prove2.me/submissions/81f50182-8d5d-4670-9d39-8d49c69ff90a

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Theorems.hex_54.hex_b4.Thm_GlobalTheory_TwInputs_Move_map_mem_of_span
import Theorems.hex_9b.hex_a0.Thm_GlobalTheory_TwInputs_Move_fmOf_smulO
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (x : NX.Fm S i j b) : fmOf s q x ∈ NX.Bsup S' i' j' b ↔ x ∈ NX.Bsup S i j b := by
  have h1 : ∀ y : NX.FmK S j, fmOf s q ((1 : NX.KB S i b) ⊗ₜ[S.Ks] y : NX.KB S i b ⊗[S.Ks] NX.FmK S j) =
      ((1 : NX.KB S' i' b) ⊗ₜ[S'.Ks] (show NX.FmK S' j' from q.φ y) : NX.KB S' i' b ⊗[S'.Ks] NX.FmK S' j') := fun y =>
    congrArg (fun z : NX.KB S' i' b => (z ⊗ₜ[S'.Ks] (show NX.FmK S' j' from q.φ y) :
      NX.KB S' i' b ⊗[S'.Ks] NX.FmK S' j')) (map_one (fracEquiv κ))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← (fmOf s q).symm_apply_apply x]
    refine map_mem_of_span (f := (fmOf s q).symm.toAddMonoidHom) (symm_smul (fmOf_smulO s q)) ?_ h
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ := q.φ.surjective y
    refine Submodule.subset_span ⟨y, (q.mk_iff y).2 hy, ?_⟩
    exact (fmOf s q).symm_apply_eq.2 (h1 y).symm
  · refine map_mem_of_span (f := (fmOf s q).toAddMonoidHom) (fmOf_smulO s q) ?_ h
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨q.φ y, (q.mk_iff y).1 hy, h1 y⟩
end GlobalTheory.TwInputs.Move
