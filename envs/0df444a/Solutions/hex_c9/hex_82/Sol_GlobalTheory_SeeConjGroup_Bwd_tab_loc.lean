-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.Bwd.tab_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:56:17.602934+00:00
-- url     : https://prove2.me/submissions/230f7a1e-54b3-48a1-a5ad-1edd36b1d102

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
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_SeeConjGroup_Bwd_ZD_mul
import Theorems.hex_87.hex_65.Thm_GlobalTheory_SeeConjGroup_Bwd_ZD_neg
import Theorems.hex_c2.hex_01.Thm_GlobalTheory_SeeConjGroup_Bwd_core
import Theorems.hex_17.hex_7d.Thm_GlobalTheory_SeeConjGroup_Bwd_ew_int
import Theorems.hex_fd.hex_9f.Thm_GlobalTheory_SeeConjGroup_Bwd_hA_abs
import Theorems.hex_2c.hex_49.Thm_GlobalTheory_SeeConjGroup_Bwd_hA_neg_left
import Theorems.hex_78.hex_db.Thm_GlobalTheory_SeeConjGroup_Bwd_tab_of
import Theorems.hex_45.hex_9a.Thm_GlobalTheory_T_hermitianForm_dualFlag_eq_reduced_frame_coordinates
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
theorem solution (h : FH (II D) g e0 f0 z0 bw bwd ew) (hβ : IsFrame β (II D).L)
    (hl : LocAt g e0 f0 z0 bw bwd ew β PP w)
    {y : (II D).Gf} {M : GL (Fin (Yc D 0).rank) (EAf D)} (hy : y ∈ (II D).Kset) (hyM : (II D).fmat y = M.val)
    (hM : M ∈ St β) (hu : upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k) :
    Tab (fun t s => ZD D PP (hA (II D) t (((II D).fmat y - 1) *ᵥ s))) e0 f0 bw bwd z0 := by
  have hm := h.mem
  refine tab_of _ e0 f0 bw bwd z0 ((II D).Lf : Set (VA (II D))) (rank_Y' D) w (fun a => (hm.1 a).1) hm.2.2 hm.2.1
    (core h hβ hl hy hyM hM hu) (fun s hs => ?_) (fun i s hs => ?_) (fun i t ht => ?_)
  · rw [hA_neg_left] at hs
    exact ZD_neg hs
  · exact (GlobalTheory.T.hermitianForm_dualFlag_eq_reduced_frame_coordinates g e0 f0 z0 bw bwd ew h β PP w hβ hl _ (K_sub_mv (II D) hy hs)).2 i
  · cases w
    · show ZD D PP (hA (II D) t (((II D).fmat y - 1) *ᵥ bw i))
      rw [hA_abs y t (bw i) _ (h.bw_w i)]
      exact ZD_mul (ew_int h i) (hA_int (II D) ht (K_sub_mv (II D) hy (hm.2.2 i).1)) hl.2.1
    · show ZD D PP (hA (II D) t (((II D).fmat y - 1) *ᵥ bwd i))
      rw [hA_abs y t (bwd i) _ (h.bwd_w i)]
      exact ZD_mul (sigA_mem (II D) (ew_int h i)) (hA_int (II D) ht (K_sub_mv (II D) hy (hm.2.2 i).2)) hl.2.2.1
