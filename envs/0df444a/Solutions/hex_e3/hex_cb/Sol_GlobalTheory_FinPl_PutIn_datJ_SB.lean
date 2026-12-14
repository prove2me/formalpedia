-- Prove2me | solution 1 for GlobalTheory.FinPl.PutIn.datJ_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:32:11.275408+00:00
-- url     : https://prove2.me/submissions/09f20509-a8da-4d24-a3cf-113c66d1cc77

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrOfMulEqZero
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorOrthogonalIdempotentsStatement
import Definitions.hex_10.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelCompIdempotentSplitTensorStatement
import Definitions.hex_e8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelRestrictedTensorFixedHalfStatement
import Definitions.hex_71.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DatumListConsEqIdempotentTensorStatement
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointIdempotentsOrthogonalSumPlacesStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PutInSplitPlacesDatumProductOnHalf
import Theorems.hex_08.hex_08.Thm_GlobalTheory_FinPl_PutIn_mem_latO_at_iff
import Theorems.hex_e3.hex_2d.Thm_GlobalTheory_FinPl_PutIn_isSBHalf_of_half_iff
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_FinPl_PutIn_datJ_nil
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_6b.hex_f9.Thm_GlobalTheory_FinPl_PutIn_eSum_cons
import Theorems.hex_33.hex_82.Thm_GlobalTheory_FinPl_PutIn_eSum_mul
import Theorems.hex_92.hex_ca.Thm_GlobalTheory_FinPl_SBHalfAt_isSBHalf_extFun_latO
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_48.hex_01.Thm_GlobalTheory_T_datum_list_cons_eq_idempotent_tensor
import Theorems.hex_69.hex_97.Thm_GlobalTheory_T_schwartzBruhat_half_tensor_orthogonal_idempotents
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_isSBHalf_halfInd
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PutIn
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace GlobalTheory.FinPl.PutIn
theorem _root_.solution (p : ι → SplitPt D k) {S T : HSp D} (α : ∀ i, Frame (p i) S n') (β : ∀ i, Frame (p i) T n)
    (Ψ : ι → Matrix n n' k → ℂ) (LS : Lat S) (LT : Lat T) (hSD : IsSelfDualC S LS) (hTD : IsSelfDualC T LT)
    (horth : ∀ i j, i ≠ j → (p i).e * (p j).e = 0) :
    ∀ J : List ι, J.Nodup → (∀ i ∈ J, Ψ i ∈ SB (Matrix n n' k)) →
      IsSBHalf (eSum p J) (latO S T (LS : Set _) (LT : Set _) fun _ => True) (datJ p α β Ψ J) := by
  intro J
  induction J with
  | nil => intro _ _; rw [datJ_nil p α β Ψ (latO S T (LS : Set _) (LT : Set _) fun _ => True)]; exact GlobalTheory.isSBHalf_halfInd _ _
  | cons i J ih =>
    intro hJ hSB
    rw [List.nodup_cons] at hJ
    have hort : ∀ j ∈ J, (p i).e * (p j).e = 0 := fun j hj => horth i j fun h => hJ.1 (h ▸ hj)
    rw [GlobalTheory.T.datum_list_cons_eq_idempotent_tensor D k ι p n n' S T α β Ψ i J hJ.1 hort, eSum_cons, add_comm]
    refine GlobalTheory.T.schwartzBruhat_half_tensor_orthogonal_idempotents D S T _ _ _ _ _ (eSum_mul p _ J fun j hj => by rw [mul_comm]; exact hort j hj) (p i).split.1
      (fun u hu => GlobalTheory.PlaceModelSum.idem_smul_latO (p i).split.1 hu) (ih hJ.2 fun j hj => hSB j (List.mem_cons_of_mem _ hj)) ?_
    exact isSBHalf_of_half_iff _ _ _ _ (fun t ht => mem_latO_at_iff (p i) _ _ t ht)
      (SBHalfAt.isSBHalf_extFun_latO D k (p i) S T n n' (α i) (β i) LS LT hSD hTD (Ψ i) (hSB i List.mem_cons_self))
end GlobalTheory.FinPl.PutIn
