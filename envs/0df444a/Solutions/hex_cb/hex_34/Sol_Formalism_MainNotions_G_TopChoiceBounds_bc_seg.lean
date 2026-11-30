-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:15.493237+00:00
-- url     : https://prove2.me/submissions/56872765-1279-4464-88ba-340de40168eb

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_9c.hex_bf.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_of
import Theorems.hex_ab.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_sub
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_hyps
import Theorems.hex_bf.hex_b5.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_enum_unique
import Theorems.hex_3e.hex_e8.Thm_Formalism_G0_Top_markedRun
import Theorems.hex_c1.hex_df.Thm_Formalism_GrowthSums_Top_segmentBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {n' : ℕ} {TT : Finset (Fin n')} {r L₁ L₂ u M₀ G' N₁ : ℕ} (hr : 1 ≤ r)
    (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) : SegmentLengthCondition n' (TT.map Fin.valEmbedding) r L₂ u G' N₁ hr := by
  obtain ⟨c0, c1, c2, c3⟩ := bc_hyps h
  have hLu := h.2.1
  have h3 := h.2.2.2.1
  intro s s' f f' hN hf hf' a b Dd
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  obtain ⟨g, hg, hgimg, hgev, hggap, _⟩ := Formalism.G0.Top.markedRun (TT.map Fin.valEmbedding) r u s c0 n3
  obtain ⟨g', hg', hgimg', hgev', hggap', _⟩ := Formalism.G0.Top.markedRun (TT.map Fin.valEmbedding) r u s' c0 n4
  have e1 : f = g := bc_enum_unique hf ⟨hg, hgimg⟩
  have e2 : f' = g' := bc_enum_unique hf' ⟨hg', hgimg'⟩
  have hS := Formalism.GrowthSums.Top.segmentBound n' (TT.map Fin.valEmbedding) L₂ (r - 1) r u M₀ G' N₁ hr c0 c1 c2 (bc_sub TT)
    h.2.2.2.2 s s' f f' n1 n2 n3 n4 n5 hf.1 hf.2 hf'.1 hf'.2
  have hmem : ∀ (φ : Fin (3 * r) → ℕ) (σ : ℕ), Enum (TT.map Fin.valEmbedding) r u σ φ → ∀ i, φ i < n' := by
    intro φ σ hφ i
    have : φ i ∈ Finset.univ.image φ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← hφ.2] at this
    exact Finset.mem_range.mp (bc_sub TT (Finset.mem_inter.mp this).1)
  have han : a < n' := hmem f s hf _
  have hbn : b < n' := hmem f' s' hf' _
  have s1 : (if s < s' then b - a else b + n' - a) < G' := hS.1
  have s2 : (a + (if s < s' then b - a else b + n' - a)) % n' = b := hS.2.1
  have s3 : (TT.map Fin.valEmbedding ∩ (Finset.range ((if s < s' then b - a else b + n' - a) + 1)).image
      (fun j => (a + j) % n')).card ≤ N₁ := hS.2.2
  have hDd : Dd = (if s < s' then b - a else b + n' - a) := bc_fwd_of han hbn (by omega) s2
  rw [hDd]
  refine ⟨by omega, s3, fun i _ => e1 ▸ hgev i, fun i _ => e2 ▸ hgev' i, ?_, ?_⟩
  · intro i hi _
    have := hggap i hi
    rw [e1]
    omega
  · intro i hi _
    have := hggap' i hi
    rw [e2]
    omega
end Formalism.MainNotions.G.TopChoiceBounds
