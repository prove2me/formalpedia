-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.locSub_le_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:05.542241+00:00
-- url     : https://prove2.me/submissions/4697ebea-e0d2-42d2-af6b-c6f6cb059997

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_6d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingPiecesSmoothStatement
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_d6.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChartStatement
import Definitions.hex_07.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartFrameMatrixRegularStatement
import Definitions.hex_3f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatricesRegularGenericStatement
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelRight
import Theorems.hex_3f.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_inv_mem_locSub
import Theorems.hex_19.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_le_locSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
theorem _root_.solution {F : Type} [Field F] {R : Subring F} {a b g : F} (hb : b ∈ R) (h : a * b = g) (hg : g ≠ 0) :
    locSub R a ≤ locSub R g := by
  refine (Subring.closure_le).2 (Set.union_subset (fun y hy => le_locSub R g hy) ?_)
  rintro _ rfl
  have ha : a ≠ 0 := left_ne_zero_of_mul (h ▸ hg)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (h ▸ hg)
  have e : a⁻¹ = b * g⁻¹ := by rw [← h]; field_simp
  rw [SetLike.mem_coe, e]
  exact (locSub R g).mul_mem (le_locSub R g hb) (inv_mem_locSub R g)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
