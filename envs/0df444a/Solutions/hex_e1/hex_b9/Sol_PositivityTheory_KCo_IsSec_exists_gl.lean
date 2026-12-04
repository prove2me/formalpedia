-- Prove2me | solution 1 for PositivityTheory.KCo.IsSec.exists_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:44:35.147985+00:00
-- url     : https://prove2.me/submissions/ee17c33e-470f-4c0c-9e1f-65fb21e6e79f

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Theorems.hex_6e.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_add
import Theorems.hex_6c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_mul_right
import Theorems.hex_7a.hex_d4.Thm_PositivityTheory_KCo_IsSec_atM
import Theorems.hex_2b.hex_01.Thm_PositivityTheory_KCo_IsSec_fstM
import Theorems.hex_d7.hex_10.Thm_PositivityTheory_KCo_IsSec_sndM
import Theorems.hex_8a.hex_b3.Thm_PositivityTheory_KCo_IsSec_extM
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β γ : Type}
open PositivityTheory.KCo.IsSec
variable (h : IsSec σ t sec)
include h
variable [Fintype β] [DecidableEq β]
namespace PositivityTheory.KCo.IsSec
theorem _root_.solution (g₁ g₂ : GL β (Fv F v)) : ∃ g : GL β (AE F E), At (evFin F v) ((g : Matrix β β (AE F E)) - 1) ∧
    (g : Matrix β β (AE F E)).map (piW t) = g₁ ∧ (g : Matrix β β (AE F E)).map (piW (t.comp σ)) = g₂ := by
  have k1 : ∀ a b : Matrix β β (Fv F v), (1 + secM sec (a - 1) (b - 1)).map (piW t) = a := fun a b => by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), h.fstM]; abel
  have k2 : ∀ a b : Matrix β β (Fv F v), (1 + secM sec (a - 1) (b - 1)).map (piW (t.comp σ)) = b := fun a b => by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), h.sndM]; abel
  have k3 : ∀ a b a' b' : Matrix β β (Fv F v), a * a' = 1 → b * b' = 1 →
      (1 + secM sec (a - 1) (b - 1)) * (1 + secM sec (a' - 1) (b' - 1)) = 1 := fun a b a' b' e1 e2 => by
    refine h.extM ?_ ?_ ?_
    · have : (1 + secM sec (a - 1) (b - 1)) * (1 + secM sec (a' - 1) (b' - 1)) - 1 =
          secM sec (a - 1) (b - 1) * (1 + secM sec (a' - 1) (b' - 1)) + secM sec (a' - 1) (b' - 1) := by noncomm_ring
      rw [this]
      exact ((h.atM _ _).kd_mul_right _).kd_add (h.atM _ _)
    · rw [Matrix.map_mul, k1, k1, e1, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [Matrix.map_mul, k2, k2, e2, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨1 + secM sec (g₁.1 - 1) (g₂.1 - 1), 1 + secM sec ((g₁⁻¹).1 - 1) ((g₂⁻¹).1 - 1), k3 _ _ _ _ g₁.mul_inv g₂.mul_inv,
    k3 _ _ _ _ g₁.inv_mul g₂.inv_mul⟩, ?_, k1 _ _, k2 _ _⟩
  rw [Units.val_mk, add_sub_cancel_left]
  exact h.atM _ _
end PositivityTheory.KCo.IsSec
