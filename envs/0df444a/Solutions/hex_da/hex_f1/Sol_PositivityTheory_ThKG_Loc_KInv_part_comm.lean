-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.KInv.part_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:36.918497+00:00
-- url     : https://prove2.me/submissions/a80e15d0-ade3-49b2-9c33-397b4fd31a84

import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
import Theorems.hex_99.hex_65.Thm_PositivityTheory_ThKG_Loc_KInv_part_mul
import Theorems.hex_20.hex_fd.Thm_PositivityTheory_ThKG_Loc_KInv_part_at
import Theorems.hex_27.hex_f2.Thm_PositivityTheory_ThKCT_Fr_mat_inj
import Theorems.hex_1c.hex_42.Thm_PositivityTheory_ThKCT_Fr_mat_mul
import Theorems.hex_09.hex_dd.Thm_PositivityTheory_ThKCT_Fr_mat_one
import Theorems.hex_64.hex_5f.Thm_PositivityTheory_ThKG_Loc_Cone_mat_inj
import Theorems.hex_70.hex_2e.Thm_PositivityTheory_ThKG_Loc_Cone_partU_idem_mem
import Theorems.hex_3a.hex_c2.Thm_PositivityTheory_ThKG_Loc_Cone_partU_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.KInv
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf PositivityTheory.ThKG.Loc.Cone
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
namespace PositivityTheory.ThKG.Loc.KInv
theorem _root_.solution {v : Pl F} {g : UA σ Y.J} (hg : g ∈ UAt σ Y (evFin F v)) (k : UA σ Y.J) :
    k * g = partU (idem_mul_self v) k * g * ((partU (idem_mul_self v) k)⁻¹ * k) := by
  have ha := idem_mul_self v
  obtain ⟨c, hc⟩ : ∃ c, c = (partU ha k)⁻¹ * k := ⟨_, rfl⟩
  have c1 : partU ha c = 1 := by
    rw [hc, part_mul, ← part_at (inv_mem (show partU ha k ∈ US.uSub σ Y v from partU_idem_mem v _) :
      _ ∈ US.uSub σ Y v)]
    nth_rewrite 1 [part_at (inv_mem (show partU ha k ∈ US.uSub σ Y v from partU_idem_mem v _) : _ ∈ US.uSub σ Y v)]
    rw [part_at (inv_mem (show partU ha k ∈ US.uSub σ Y v from partU_idem_mem v _) : _ ∈ US.uSub σ Y v),
      inv_mul_cancel]
  have c2 : idem F v • (mat c - 1) = 0 := by rw [← partU_sub_one ha, c1, Fr.mat_one, sub_self]
  have c3 : idem F v • (mat g - 1) = mat g - 1 := by rw [← partU_sub_one ha, part_at hg]
  have c4 : g * c = c * g := Cone.mat_inj (by
    have l : (mat g - 1) * (mat c - 1) = 0 := by rw [← c3, smul_mul_assoc, ← mul_smul_comm, c2, mul_zero]
    have r : (mat c - 1) * (mat g - 1) = 0 := by rw [← c3, mul_smul_comm, ← smul_mul_assoc, c2, zero_mul]
    rw [Fr.mat_mul, Fr.mat_mul, ← sub_eq_zero, ← sub_self (0 : Matrix _ _ _)]
    nth_rewrite 1 [← l]
    rw [← r]
    noncomm_ring)
  rw [← hc, mul_assoc, c4, hc]; group
end PositivityTheory.ThKG.Loc.KInv
