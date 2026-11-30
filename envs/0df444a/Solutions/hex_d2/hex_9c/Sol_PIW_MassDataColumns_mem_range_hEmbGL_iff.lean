-- Prove2me | solution 1 for PIW.MassDataColumns.mem_range_hEmbGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:21.859853+00:00
-- url     : https://prove2.me/submissions/e24387fc-d2ec-4718-b41c-b2ddf4410a91

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
import Theorems.hex_b3.hex_32.Thm_PIW_MassDataColumns_hEmb_col_frame
import Theorems.hex_ab.hex_55.Thm_PIW_MassDataColumns_hEmb_row_frame
import Theorems.hex_4d.hex_c0.Thm_PIW_MassDataColumns_eq_hEmb_of
import Theorems.hex_1e.hex_83.Thm_MassDataIdxStIm_hEmb_inj
import Theorems.hex_54.hex_a4.Thm_PIW_MassDataColumns_hEmbGL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (M : GL (Idx r k) A) :
    M ∈ (hEmbGL (A := A) r k).range ↔
      (∀ s, ¬ IsW s → ∀ t, (M : Matrix (Idx r k) (Idx r k) A) t s = (1 : Matrix (Idx r k) (Idx r k) A) t s) ∧
      (∀ s, ¬ IsW s → ∀ t, ((M⁻¹ : GL (Idx r k) A) : Matrix (Idx r k) (Idx r k) A) s t =
        (1 : Matrix (Idx r k) (Idx r k) A) s t) := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨fun s hs t => hEmb_col_frame _ s hs t, fun s hs t => ?_⟩
    rw [← map_inv, hEmbGL_val]
    exact hEmb_row_frame _ s hs t
  · rintro ⟨hc, hr⟩
    set Mm : Matrix (Idx r k) (Idx r k) A := (M : Matrix (Idx r k) (Idx r k) A)
    set Nm : Matrix (Idx r k) (Idx r k) A := ((M⁻¹ : GL (Idx r k) A) : Matrix (Idx r k) (Idx r k) A)
    have hNM : Nm * Mm = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hMN : Mm * Nm = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

    have hcN : ∀ s, ¬ IsW s → ∀ t, Nm t s = (1 : Matrix (Idx r k) (Idx r k) A) t s := by
      intro s hs t
      have h1 := congrFun (congrFun hNM t) s
      rw [Matrix.mul_apply] at h1
      have h2 : ∑ x, Nm t x * Mm x s = Nm t s := by
        rw [Finset.sum_eq_single s]
        · rw [hc s hs s, Matrix.one_apply_eq, mul_one]
        · intro b _ hb
          rw [hc s hs b, Matrix.one_apply_ne hb, mul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      exact h2.symm.trans h1

    have hrM : ∀ s, ¬ IsW s → ∀ t, Mm s t = (1 : Matrix (Idx r k) (Idx r k) A) s t := by
      intro s hs t
      have e := eq_hEmb_of Mm Nm hNM hc hr
      exact (congrFun (congrFun e s) t).trans (hEmb_row_frame _ s hs t)
    have eM := eq_hEmb_of Mm Nm hNM hc hr
    have eN := eq_hEmb_of Nm Mm hMN hcN hrM
    let B : Matrix (Fin k) (Fin k) A := fun i j => Mm (wI i) (wI j)
    let B' : Matrix (Fin k) (Fin k) A := fun i j => Nm (wI i) (wI j)
    have hBB' : B * B' = 1 := by
      apply MassDataIdxStIm.hEmb_inj (r := r)
      rw [← MassDataIdxStIm.hEmb_mul, MassDataIdxStIm.hEmb_one]
      show hEmb r (fun i j => Mm (wI i) (wI j)) * hEmb r (fun i j => Nm (wI i) (wI j)) = 1
      rw [← eM, ← eN, hMN]
    have hB'B : B' * B = 1 := by
      apply MassDataIdxStIm.hEmb_inj (r := r)
      rw [← MassDataIdxStIm.hEmb_mul, MassDataIdxStIm.hEmb_one]
      show hEmb r (fun i j => Nm (wI i) (wI j)) * hEmb r (fun i j => Mm (wI i) (wI j)) = 1
      rw [← eM, ← eN, hNM]
    refine ⟨⟨B, B', hBB', hB'B⟩, Units.ext ?_⟩
    rw [hEmbGL_val]
    exact eM.symm
end PIW.MassDataColumns
