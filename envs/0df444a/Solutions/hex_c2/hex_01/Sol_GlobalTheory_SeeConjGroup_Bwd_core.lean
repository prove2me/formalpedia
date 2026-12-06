-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.Bwd.core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:39:32.126396+00:00
-- url     : https://prove2.me/submissions/f17e62b1-63fd-455b-b787-e8d1c61cd1a3

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianFormDualFlagEqReducedFrameCoordinatesStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanAddSmulLatticeOfFrameCoeffsZmodStatement
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_SeeConjGroup_Bwd_entry_zero
import Theorems.hex_60.hex_bb.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_mem
import Theorems.hex_19.hex_09.Thm_GlobalTheory_SeeConjGroup_Bwd_mem_hat
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_SeeConjGroup_Bwd_rank_Y
import Theorems.hex_1a.hex_45.Thm_GlobalTheory_SeeConjGroup_Bwd_sub_add_mv
import Theorems.hex_45.hex_9a.Thm_GlobalTheory_T_hermitianForm_dualFlag_eq_reduced_frame_coordinates
import Theorems.hex_02.hex_39.Thm_GlobalTheory_T_residueCoordinatesInFrame_linear_stabiliser
import Theorems.hex_f8.hex_9f.Thm_P2M_GlobalTheory_SeeConjGroup_Bwd_rank_Y__7dd679fabb41
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7}
variable {g : ℕ} {e0 f0 : Fin D.R.rS → VA (II D)} {z0 : VA (II D)} {bw bwd : Fin D.R.k → VA (II D)} {ew : EAf D}
  {β : GL (Fin (Yc D 0).rank) (EAf D)} {PP : Pl D.host.E} {w : Bool}
theorem solution (h : FH (II D) g e0 f0 z0 bw bwd ew) (hβ : IsFrame β (II D).L) (hl : LocAt g e0 f0 z0 bw bwd ew β PP w)
    {y : (II D).Gf} {M : GL (Fin (Yc D 0).rank) (EAf D)} (hy : y ∈ (II D).Kset) (hyM : (II D).fmat y = M.val)
    (hM : M ∈ St β) (hu : upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k)
    (p q : Fin (Yc D 0).rank)
    (hpq : q.1 ≤ p.1 ∨ (D.R.rS ≤ p.1 ∧ p.1 < D.R.rS + D.R.k ∧ q.1 = D.R.rS + D.R.k)) :
    ZD D PP (hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) p)
      (((II D).fmat y - 1) *ᵥ flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q)) := by
  have hm := h.mem
  set s : VA (II D) := flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q with hs
  have hsL : s ∈ (II D).Lf := by
    refine flag_mem e0 f0 (basisOrRevDual w bw bwd) z0 ((II D).Lf : Set (VA (II D))) (rank_Y' D) (fun a => (hm.1 a).1)
      (fun a => (hm.1 a).2) (fun i => ?_) hm.2.1 q
    cases w
    · exact (hm.2.2 _).2
    · exact (hm.2.2 _).1
  have hv : ((II D).fmat y - 1) *ᵥ s ∈ (II D).Lf := K_sub_mv (II D) hy hsL
  intro h1
  rw [(GlobalTheory.T.hermitianForm_dualFlag_eq_reduced_frame_coordinates g e0 f0 z0 bw bwd ew h β PP w hβ hl _ hv).1 p h1]
  obtain ⟨hadd, -, hmul⟩ := GlobalTheory.T.residueCoordinatesInFrame_linear_stabiliser β (II D).L hβ PP
  have hsH := (mem_hat (II D).L s).1 hsL
  have hvH := (mem_hat (II D).L _).1 hv
  have e1 := hadd _ hvH _ hsH
  have e2 := hmul M hM s hsH
  have e3 : ((II D).fmat y - 1) *ᵥ s + s = M.val *ᵥ s := by
    rw [← hyM]; exact sub_add_mv y s
  have e4 : ∀ i, redV β PP s i = if i = q then 1 else 0 := by
    intro i
    obtain ⟨hm', e⟩ := hl.2.2.2 i q
    unfold redV
    exact (dif_pos hm').trans e
  have e5 : redV β PP (((II D).fmat y - 1) *ᵥ s) p + redV β PP s p =
      (((redFn β PP M : GL _ (kP PP)) : Matrix _ _ (kP PP)) *ᵥ redV β PP s) p := by
    rw [← e2, ← e3]
    exact (congrFun e1 p).symm
  have e6 : (((redFn β PP M : GL _ (kP PP)) : Matrix _ _ (kP PP)) *ᵥ redV β PP s) p =
      ((redFn β PP M : GL _ (kP PP)) : Matrix _ _ (kP PP)) p q := by
    simp only [Matrix.mulVec, dotProduct, e4, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e6, entry_zero (rank_Y D) _ _ hu p q hpq, e4] at e5
  exact add_eq_right.1 e5
