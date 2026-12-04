-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.perpD_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:09.0475+00:00
-- url     : https://prove2.me/submissions/1ad074b1-d0c7-4c4d-8de0-9d21d1c0b41a

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_2c.hex_a8.Thm_GlobalTheory_CompanionTheory_PosYGlobal_mem_perpD_iff
import Theorems.hex_3e.hex_95.Thm_GlobalTheory_CompanionTheory_PosYGlobal_bform_nrm
import Theorems.hex_1c.hex_3d.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.PosYGlobal
theorem _root_.solution {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hB : Stb d B)
    (h : A ≤ perpD (conjE E) d B) : B ≤ perpD (conjE E) d A := by
  intro b hb
  refine (mem_perpD_iff d A b).2 fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := stb_ex hB hb
  rw [bform_nrm, (mem_perpD_iff d B a).1 (h ha) c hc, map_zero]
end GlobalTheory.CompanionTheory.PosYGlobal
