-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.EtaConj.conj_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:57.498803+00:00
-- url     : https://prove2.me/submissions/6348e0e2-6393-49ca-bb01-1407b90097ba

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_8a.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbedding
import Definitions.hex_85.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylConjParabolicProj
import Theorems.hex_5d.hex_bd.Thm_GlobalTheory_CompanionTheory_BZPhiPG_EtaConj_castM_val
import Theorems.hex_11.hex_45.Thm_GlobalTheory_CompanionTheory_BZPhiPG_EtaConj_piPerm_cast
import Theorems.hex_70.hex_5e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_EtaConj_conj_entry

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.EtaConj
open GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.EtaConj
theorem _root_.solution (i t : ℕ) (h : Mir k (i + (t + 1))) (s s' : Σ x, Two (Fin (i + 1)) (Fin (t + 1)) x) :
    (wGL k i t * ((castM k (by omega) h : Mir k ((i + 1) + t)) : GL (Fin ((i + 1) + t + 1)) k) * (wGL k i t)⁻¹).val
        (eGP (i + 1) t s) (eGP (i + 1) t s') =
      (h : GL (Fin (i + (t + 1) + 1)) k).val (ePG i (t + 1) s) (ePG i (t + 1) s') := by
  rw [← piPerm_cast, ← piPerm_cast, conj_entry, castM_val]
  rfl
end GlobalTheory.CompanionTheory.BZPhiPG.EtaConj
