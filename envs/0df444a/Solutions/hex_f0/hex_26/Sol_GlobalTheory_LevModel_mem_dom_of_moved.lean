-- Prove2me | solution 1 for GlobalTheory.LevModel.mem_dom_of_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:12.227837+00:00
-- url     : https://prove2.me/submissions/bba3d855-f40a-4a9a-8b50-ae209e1011d7

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjIsometryMovesCoverPoint
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFramedLiftsEquivMovedGroupCosets
import Theorems.hex_ab.hex_96.Thm_GlobalTheory_LevModel_map_inv_mul_map
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_e4.hex_f4.Thm_GlobalTheory_FrameDom_mem_dom_of_isometry
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevModel
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LevModel
theorem _root_.solution {X₂ X : Data E r} (δ : GL (Fin r) E) (hp : X₂.p0 = X.p0) (hΨ : X₂.Ψ = X.Ψ) (hG : X₂.Gm = X.Gm)
    (hiso : ∀ v w, herm X₂.Gm ((δ : Matrix (Fin r) (Fin r) E).mulVec v) ((δ : Matrix (Fin r) (Fin r) E).mulVec w) =
      herm X₂.Gm v w)
    {x : Frame X₂.Ψ r} {x' : Frame X.Ψ r} (hm : Moved X₂ X δ x x') (hx' : x' ∈ X.dom) : x ∈ X₂.dom := by
  refine GlobalTheory.FrameDom.mem_dom_of_isometry E r X₂ X δ⁻¹ hp (fun τ => by rw [hΨ]) (fun v w => ?_) x' x hx' fun τ h₂ h₁ => ?_
  · have e : ∀ u : Fin r → E, (δ : Matrix (Fin r) (Fin r) E).mulVec
        (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec u) = u := fun u => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have h := hiso (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec v)
      (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec w)
    rw [e, e] at h
    rw [← h, hG]
  · rw [hm τ h₁ h₂, ← Matrix.mul_assoc, map_inv_mul_map, Matrix.one_mul]
end GlobalTheory.LevModel
