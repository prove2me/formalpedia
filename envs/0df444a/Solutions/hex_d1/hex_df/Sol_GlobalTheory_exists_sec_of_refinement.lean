-- Prove2me | solution 1 for GlobalTheory.exists_sec_of_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:56:35.44508+00:00
-- url     : https://prove2.me/submissions/3b5609ad-dd20-4efb-bad5-7ca515278111

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_af.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sec_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
namespace GlobalTheory
theorem _root_.solution {M : LB X} (hM : M.IsLB) {α : Type} (W : α → X.Opens) (i : α → M.ι)
    (hW : ∀ a, W a ≤ M.U (i a)) (hc : ∀ y : X, ∃ a, y ∈ W a) (t : ∀ a, Γ(X, W a))
    (ht : ∀ (y : X) a b, y ∈ W a → y ∈ W b → gs (𝟙 X) y _ (t a) =
      (gm (𝟙 X) y (M.U (i a) ⊓ M.U (i b)) (M.g (i a) (i b))).val * gs (𝟙 X) y _ (t b)) :
    ∃ u : M.Sec, ∀ (y : X) k a, y ∈ M.U k → y ∈ W a → gs (𝟙 X) y _ (u.f k) =
      (gm (𝟙 X) y (M.U k ⊓ M.U (i a)) (M.g k (i a))).val * gs (𝟙 X) y _ (t a) := by
  have glue : ∀ k, ∃ c : Γ(X, M.U k), ∀ (y : X) a, y ∈ M.U k → y ∈ W a → gs (𝟙 X) y _ c =
      (gm (𝟙 X) y (M.U k ⊓ M.U (i a)) (M.g k (i a))).val * gs (𝟙 X) y _ (t a) := by
    intro k
    obtain ⟨v, hv⟩ : ∃ v : ∀ a, Γ(X, M.U k ⊓ W a), ∀ (y : X) a, y ∈ M.U k ⊓ W a → gs (𝟙 X) y _ (v a) =
        (gm (𝟙 X) y (M.U k ⊓ M.U (i a)) (M.g k (i a))).val * gs (𝟙 X) y _ (t a) :=
      ⟨fun a => resG X (inf_le_inf_left _ (hW a)) (M.g k (i a)).val * resG X inf_le_right (t a), fun y a hy => by
        rw [gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy,
          gs_unit (𝟙 X) y (M.U k ⊓ M.U (i a)) ⟨hy.1, hW a hy.2⟩]⟩
    obtain ⟨c, hc', -⟩ := DVR.sec_glue (M.U k) (fun a => M.U k ⊓ W a) (fun _ => inf_le_left) (fun y hy => by
        obtain ⟨a, ha⟩ := hc y
        exact Opens.mem_iSup.2 ⟨a, hy, ha⟩) v (fun a b => fn_ext fun y hy => by
        rw [gs_res _ y _ hy, gs_res _ y _ hy, hv y a hy.1, hv y b hy.2, ht y a b hy.1.2 hy.2.2, ← mul_assoc,
          ← Units.val_mul, gm_cocycle hM (𝟙 X) y hy.1.1 (hW a hy.1.2) (hW b hy.2.2)])
    refine ⟨c, fun y a hk ha => ?_⟩
    have hy : y ∈ M.U k ⊓ W a := ⟨hk, ha⟩
    exact (gs_res (𝟙 X) y inf_le_left hy c).symm.trans ((congrArg (gs (𝟙 X) y _) (hc' a)).trans (hv y a hy))
  choose c hc' using glue
  refine ⟨secOfGerm c fun y k k' hk hk' => ?_, fun y k a hk ha => hc' k y a hk ha⟩
  obtain ⟨a, ha⟩ := hc y
  rw [hc' k y a hk ha, hc' k' y a hk' ha, ← mul_assoc, ← Units.val_mul, gm_cocycle hM (𝟙 X) y hk hk' (hW a ha)]
end GlobalTheory
