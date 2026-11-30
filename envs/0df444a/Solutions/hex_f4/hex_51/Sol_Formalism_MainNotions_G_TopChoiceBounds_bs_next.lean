-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bs_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:34.259137+00:00
-- url     : https://prove2.me/submissions/d4794d94-18a4-4186-b3bc-7ff2509e3d4e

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
import Theorems.hex_8c.hex_25.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_le
import Theorems.hex_9c.hex_bf.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_of
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_hyps
import Theorems.hex_a9.hex_63.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_next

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
variable {n' : ℕ}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {TT : Finset (Fin n')} {r L₁ L₂ u M₀ G' N₁ : ℕ} (hr : 1 ≤ r)
    (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) (x : Fin n') (hx : x ∈ TT) (hev : Even x.val) :
    ∃ (d : ℕ) (e : Fin n'), 1 ≤ d ∧ d ≤ G' ∧ e ∈ TT ∧ Even e.val ∧ e ≠ x ∧ cdist x e = d ∧
      ((TT.map Fin.valEmbedding) ∩ (Finset.Ioo 0 d).image (fun j => (x.val + j) % n')).card ≤ N₁ := by
  obtain ⟨_, _, _, c3⟩ := bc_hyps h
  have h3 : 3 * G' ≤ n' := h.2.2.2.1
  obtain ⟨d, d1, d2, dT, dE, _, dN⟩ := bc_next hr h x.val (Finset.mem_map.mpr ⟨x, hx, rfl⟩) hev
  obtain ⟨e, heT, hev'⟩ := Finset.mem_map.mp dT
  have hev'' : e.val = (x.val + d) % n' := hev'
  have hcd : cdist x e = d := bc_fwd_of x.isLt e.isLt (by omega) hev''.symm
  refine ⟨d, e, d1, d2, heT, by rw [hev'']; exact dE, ?_, hcd, dN⟩
  rintro rfl
  have : cdist e e = 0 := by
    show fwd n' e.val e.val = 0
    rw [bc_fwd_le e.isLt le_rfl, Nat.sub_self]
  omega
end Formalism.MainNotions.G.TopChoiceBounds
