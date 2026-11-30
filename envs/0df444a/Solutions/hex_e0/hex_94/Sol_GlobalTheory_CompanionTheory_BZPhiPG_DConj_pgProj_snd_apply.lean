-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.DConj.pgProj_snd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:16:45.729591+00:00
-- url     : https://prove2.me/submissions/056b6237-503d-43bc-a342-26343f5038c5

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_34.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjective
import Definitions.hex_16.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomy
import Definitions.hex_0f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCommuteShiftedEmbedding
import Theorems.hex_95.hex_79.Thm_GlobalTheory_CompanionTheory_BZMir_GpExists_unip_apply_last_last
import Theorems.hex_3f.hex_46.Thm_GlobalTheory_CompanionTheory_BZMir_GpExists_unip_apply_of_ne_last
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.DConj
open GlobalTheory.CompanionTheory.BZPhiPG.Cells GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.BZPhiPhi
open GlobalTheory.CompanionTheory.BZMir.GpExists (unip_apply_of_ne_last unip_apply_last_last)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.DConj
theorem _root_.solution (I T : ℕ) (g : HPG k I T) (a b : Fin T) :
    ((pgProj k I T g).2 : GL (Fin T) k).val a b =
      ((g : Mir k (I + T)) : GL (Fin (I + T + 1)) k).val (ePG I T ⟨true, a⟩) (ePG I T ⟨true, b⟩) := by
  show (leviProj k (ePG I T) (hpgIncl k I T g) true).val a b = _
  rw [leviProj_apply]
  rfl
end GlobalTheory.CompanionTheory.BZPhiPG.DConj
