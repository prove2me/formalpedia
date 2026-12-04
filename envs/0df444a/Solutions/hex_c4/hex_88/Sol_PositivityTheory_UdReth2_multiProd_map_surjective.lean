-- Prove2me | solution 1 for PositivityTheory.UdReth2.multiProd_map_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:05:37.767545+00:00
-- url     : https://prove2.me/submissions/c1645da2-4e54-48ea-b49e-262410e877c0

import Mathlib
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_b4.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_PiTensorProductMapSurjective
import Theorems.hex_f5.hex_92.Thm_PositivityTheory_UdReth2_piTensorProduct_map_surjective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a6.hex_5d.Thm_GlobalTheory_CompanionTheory_AdjQuot_parIndMap_surjective
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.UdReth2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.UdReth2
theorem _root_.solution {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
    [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n) {X Y : α → Type}
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    {π : ∀ a, Representation ℂ (GL (m a) k) (X a)} {σ : ∀ a, Representation ℂ (GL (m a) k) (Y a)}
    (hπ : ∀ a, IsSmooth (π a)) (f : ∀ a, (π a).IntertwiningMap (σ a)) (hf : ∀ a, Function.Surjective (f a)) :
    ∃ F : (multiProd e π).IntertwiningMap (multiProd e σ), Function.Surjective F :=
  ⟨parIndMap e (piTensorInt f), GlobalTheory.CompanionTheory.AdjQuot.parIndMap_surjective e (isSmooth_piTensor hπ) _
    (piTensorProduct_map_surjective (fun a => (f a).toLinearMap) hf)⟩
end PositivityTheory.UdReth2
