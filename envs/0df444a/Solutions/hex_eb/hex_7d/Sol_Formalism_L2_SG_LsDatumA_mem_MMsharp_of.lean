-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.mem_MMsharp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:43.171131+00:00
-- url     : https://prove2.me/submissions/df315490-d75b-474d-86b4-43a64f975bb3

import Mathlib
import Definitions.hex_8b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_XLeSpanRight
import Definitions.hex_86.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExistsOfMemSmulLat
import Definitions.hex_a3.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumATools
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_b2.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GramMMUnitOfTerm
import Theorems.hex_43.hex_23.Thm_Formalism_L2_SG_LsDatumA_hR_add
import Theorems.hex_ea.hex_3a.Thm_Formalism_L2_SG_LsDatumA_hR_smul
import Theorems.hex_b0.hex_a2.Thm_Formalism_L2_SG_LsDatumA_hR_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (t : Term V M r) {u : V} (hu : u ∈ Submodule.span E (Set.range (H.MMfam t)))
    (hd : ∀ i, H.h u (H.MMfam t i) ∈ M.L.O) : u ∈ MMsharp H t := by
  have hcj : ∀ c ∈ M.L.O, M.L.cj c ∈ M.L.O := by
    intro c hc
    rw [M.L.O_def] at hc ⊢
    exact hc.map ((M.L.cj : E →ₐ[F] E).restrictScalars 𝒪[F])
  refine ⟨hu, fun m hm => ?_⟩
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hd i
  | zero =>
    rw [hR_zero]
    exact M.L.O.zero_mem
  | add a b _ _ ha hb =>
    rw [hR_add]
    exact M.L.O.add_mem ha hb
  | smul c x _ hx =>
    rw [Subring.smul_def, hR_smul]
    exact M.L.O.mul_mem (hcj c c.2) hx
end Formalism.L2.SG.LsDatumA
