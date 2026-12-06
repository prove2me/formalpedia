-- Prove2me | solution 1 for GlobalTheory.ZetaLaw.levDatum_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:19.711692+00:00
-- url     : https://prove2.me/submissions/f671b47a-09d5-4c21-86d4-bede60d5aece

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_a3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatedThetaCharactersRestrictionRamificationStatement
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLevelDatumVectorTransformsByLevelCharacter
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_ZetaLaw_omegaG_mul_right
import Theorems.hex_b0.hex_99.Thm_GlobalTheory_ZetaLaw_omegaQ_mul_right
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_AdjDatumMove_red_actO
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_FinWeilForm_actO_actO_inv
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ea.hex_f8.Thm_P2M_GlobalTheory_AdjDatumMove_isHalf_actO__689e6a0b0565
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ZetaLaw
open GlobalTheory.AdjDatumMove
variable {D : D7}
open Formalism.IndefR.Lev (finE)
namespace GlobalTheory.ZetaLaw
theorem _root_.solution (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
    (L : LevDat D.host.E ℂ T.rank) (hs : L.s = 0) (Q : Finset (Pl D.host.E)) (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (e : AE D) (hr : T.rank ≤ S.rank) (h : GA D T) (sh : finE T h ∈ St βT)
    (hγ : ∀ PP ∈ L.Pg, redFn βT PP (finE T h) ∈ blockTri (blkOf L.r L.t))
    (hP : (fun PP : ↥L.Pg => upperLeftBlock L.hr (redFn βT PP.1 (finE T h))) ∈ L.P.H) (x : WO S T) :
    levDatum S T βS βT L Q m e (actO S T 1⁻¹ h⁻¹ x) =
      ((L.P.chi ⟨_, hP⟩ : ℂˣ) : ℂ) *
        (∏ PP ∈ L.Pg, ((m PP (Matrix.GeneralLinearGroup.det (redFn βT PP (finE T h))) : ℂˣ) : ℂ)⁻¹) *
        (∏ PP ∈ Q, ((m PP (Matrix.GeneralLinearGroup.det (redFn βT PP (finE T h))) : ℂˣ) : ℂ)⁻¹) *
        levDatum S T βS βT L Q m e x := by
  have s1 : finE S (1 : GA D S) ∈ St βS := by rw [map_one]; exact one_mem _
  have s1' : finE S (1 : GA D S)⁻¹ ∈ St βS := by rw [inv_one]; exact s1
  have sh' : finE T h⁻¹ ∈ St βT := by rw [map_inv]; exact inv_mem sh
  have hG1 : ∀ PP, redFn βS PP (finE S (1 : GA D S)⁻¹) = 1 := fun PP => by rw [inv_one, map_one, redFn_one]
  have hH : ∀ PP, (redFn βT PP (finE T h⁻¹))⁻¹ = redFn βT PP (finE T h) := fun PP => by
    rw [map_inv, redFn_inv sh, inv_inv]
  unfold levDatum
  by_cases hx : IsHalf (cA D e) x ∧ IsIntM (frMapAdj S T βS βT x)
  · have h1 := red_actO S T βS βT s1' sh' hx.2
    have h2 : ∀ PP, redM PP (frMapAdj S T βS βT (actO S T 1⁻¹ h⁻¹ x)) =
        redM PP (frMapAdj S T βS βT x) * (redFn βT PP (finE T h)).val := fun PP => by
      rw [h1.2 PP, hG1 PP, hH PP, Units.val_one, Matrix.one_mul]
    rw [if_pos hx, if_pos ⟨isHalf_actO' _ _ hx.1, h1.1⟩, funext h2,
      omegaG_mul_right L hs m (fun PP => redFn βT PP (finE T h)) hγ hP, omegaQ_mul_right hr Q m]
    ring
  · rw [if_neg hx, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    have e' := GlobalTheory.AdelicLatMove.actO_actO_inv S T (1 : GA D S) h x
    have h3 := isHalf_actO' (1 : GA D S) h h1
    have h4 := (red_actO S T βS βT s1 sh h2).1
    rw [e'] at h3 h4
    exact hx ⟨h3, h4⟩
end GlobalTheory.ZetaLaw
