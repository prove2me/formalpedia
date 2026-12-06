-- Prove2me | solution 1 for GlobalTheory.MidJacTransport.glEquiv_leviEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:30.392737+00:00
-- url     : https://prove2.me/submissions/037de5ff-d4fc-4f6e-92eb-ec758151a9b0

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Definitions.hex_f1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetFieldIsoTransport
import Theorems.hex_08.hex_22.Thm_GlobalTheory_FieldTransportInd_levMap_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.MidJacTransport
open GlobalTheory.FieldTransportInd GlobalTheory.ThK.DetProd
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
variable {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] {N : ℕ}
namespace GlobalTheory.MidJacTransport
theorem _root_.solution (ψ : K ≃+* L) (e : (Σ a, m a) ≃ Fin N) (g : Levi K m) :
    GlobalTheory.LFun.SplitTie.glEquiv N ψ (leviEmb K e g) = leviEmb L e (levMap ψ g) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := e.surjective j
  show ψ ((leviEmb K e g : Matrix (Fin N) (Fin N) K) _ _) = _
  by_cases hab : a = b
  · subst hab
    rw [leviEmb_apply_same, leviEmb_apply_same, levMap_apply]
    rfl
  · rw [leviEmb_apply_ne K e g hab, leviEmb_apply_ne L e _ hab, map_zero]
end GlobalTheory.MidJacTransport
