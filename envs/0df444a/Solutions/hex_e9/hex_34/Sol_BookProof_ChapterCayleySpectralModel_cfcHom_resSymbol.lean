-- Prove2me | solution 1 for BookProof.ChapterCayleySpectralModel.cfcHom_resSymbol
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T09:57:00.897564+00:00
-- url     : https://prove2.me/submissions/b4dd82c2-a8b2-4039-ab9c-7126b42ceeb6

-- Generated from ChapterCayleySpectralModel.lean — solution of BookProof.ChapterCayleySpectralModel.cfcHom_resSymbol
import Mathlib
import Definitions.hex_0b.hex_e2.Def_ChapterCayleySpectralModel
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_da.hex_57.Def_ChapterCayleyTransform
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.ChapterCayleySpectralModel



open scoped InnerProductSpace
open MeasureTheory


open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent
open BookProof.ChapterCayleyTransform BookProof.ChapterAbelianGelfandModel
open BookProof.ChapterSpectralMultiplication
open BookProof.ChapterCayleyTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : UnboundedSelfAdjoint H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : UnboundedSelfAdjoint H)

set_option maxHeartbeats 1000000 in
theorem solution (y : H) :
    cfcHom (isStarNormal_cayleyCLM T) (resSymbol T) y = ((T.res (-1) y : T.domain) : H) := by

  rw [cfcHom_resSymbol_eq, res_neg_one_eq_cayley]
  simp
