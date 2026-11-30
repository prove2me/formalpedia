-- Prove2me | solution 1 for GlobalTheory.DegCnt.LiftS.p_II
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:12:27.8141+00:00
-- url     : https://prove2.me/submissions/51476bbc-d180-47c6-a59d-23ebb712139b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_DegCnt_LiftS_e_mem_Xa
import Theorems.hex_4d.hex_25.Thm_GlobalTheory_DegCnt_LiftS_p_e
import Theorems.hex_8d.hex_42.Thm_GlobalTheory_DegCnt_LiftS_p_Xa
import Theorems.hex_2f.hex_fb.Thm_GlobalTheory_DegCnt_LiftS_p_mem
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.LiftS
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegCnt.LiftS
theorem _root_.solution (h0 : II N.F N.F' ⊓ N.F.Xa N.j = ⊥) {y : V} (hy : y ∈ II N.F N.F') : pI N y = y := by
  have key : N.F.X ≤ (N.F.Xa N.j).comap (LinearMap.id - pI N) := by
    show Submodule.span K ((fun b : Fin r => N.F.e b.castSucc) '' {b | b.val < r}) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨b, -, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply]
    by_cases hbj : N.j ≤ b.val
    · rw [p_e N b hbj, sub_self]
      exact Submodule.zero_mem _
    · have hb : N.F.e b.castSucc ∈ N.F.Xa N.j := e_mem_Xa N.F b (by omega)
      rw [p_Xa N hb, sub_zero]
      exact hb
  have hX : y ∈ N.F.X := (Submodule.mem_inf.1 hy).1
  have hm : y - pI N y ∈ II N.F N.F' ⊓ N.F.Xa N.j :=
    Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hy (p_mem N y), key hX⟩
  rw [h0, Submodule.mem_bot] at hm
  exact (sub_eq_zero.1 hm).symm
end GlobalTheory.DegCnt.LiftS
