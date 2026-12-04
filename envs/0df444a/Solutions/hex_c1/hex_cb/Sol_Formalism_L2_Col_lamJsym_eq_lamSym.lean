-- Prove2me | solution 1 for Formalism.L2.Col.lamJsym_eq_lamSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:59:50.516272+00:00
-- url     : https://prove2.me/submissions/cc859774-7814-424a-9280-6b760179b8e1

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_2b.hex_67.Thm_Formalism_L2_Col_supSum_map_eq
import Theorems.hex_a0.hex_63.Thm_Formalism_L2_Col_chiSymF_val
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_ec.hex_0a.Thm_Formalism_L2_Col_glmChi_apply
import Theorems.hex_d8.hex_29.Thm_Formalism_L2_Col_glmPsi_apply
import Theorems.hex_07.hex_90.Thm_Formalism_L2_Col_glm_blkDet
import Theorems.hex_c2.hex_83.Thm_Formalism_L2_Col_supSum_restr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k rS t j : ℕ} (ht : 0 < t)
    (hn : k + 2 * rS + 1 + j * t ≤ n) (h : k + 2 * rS + 1 ≤ n) (M : ↥(HJsym κ n k (k + 2 * rS + 1) t j rS h)) :
    σ₀ ((lamJsym ψ χ n k (k + 2 * rS + 1) t j rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamSym (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) k rS t j ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by
  unfold lamJsym lamPar Formalism.L2.Forms.lamSym Formalism.L2.Forms.lamJ Formalism.L2.Forms.rSym
  rw [MonoidHom.mul_apply, Units.val_mul, map_mul]
  congr 1
  · rw [MonoidHom.comp_apply, chiSymF_val rfl]
    have e1 : ((HPar0 h (List.replicate j t) (HPsymF κ (k + 2 * rS + 1) k rS) M).1 : Matrix (Fin (k + 2 * rS + 1)) (Fin (k + 2 * rS + 1)) κ) =
        restr h (M.1 : Matrix (Fin n) (Fin n) κ) := rfl
    rw [e1, supSum_restr, ← glmPsi_apply e σ₀ ψ]
    congr 1
    refine supSum_map_eq e _ (fun x hx => ?_) _
    unfold SPsymF
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h' => h'.2
    · exact fun h' => ⟨by omega, h'⟩
  · rw [MonoidHom.comp_apply, detChar_apply, List.length_replicate, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun s hs => ?_
    have h2 := glm_blkDet e ht (Finset.mem_range.1 hs) hn (Subgroup.inclusion (HPar_le h (List.replicate j t) _) M)
    have h3 : (((Subgroup.inclusion (HPar_le h (List.replicate j t) (HPsymF κ (k + 2 * rS + 1) k rS)) M).1 : GL (Fin n) κ) :
        Matrix (Fin n) (Fin n) κ) = (M.1 : Matrix (Fin n) (Fin n) κ) := rfl
    rw [h3] at h2
    rw [← h2]
    exact (glmChi_apply e σ₀ (χ s) _).symm
end Formalism.L2.Col
