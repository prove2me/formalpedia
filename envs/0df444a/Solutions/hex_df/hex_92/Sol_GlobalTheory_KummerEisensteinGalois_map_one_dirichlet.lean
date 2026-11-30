-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.map_one_dirichlet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:48:31.799242+00:00
-- url     : https://prove2.me/submissions/f7736a42-d45c-4339-843f-e6154855382f

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_d1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MapOneDirichlet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution {K L : Type} [Field K] [Field L] (f : K →+* L) (q : ℕ) (x : ZMod q) :
    f ((1 : DirichletCharacter K q) x) = (1 : DirichletCharacter L q) x := by
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    simp [MulChar.one_apply_coe]
  · simp [MulChar.map_nonunit _ h]
end GlobalTheory.KummerEisensteinGalois
