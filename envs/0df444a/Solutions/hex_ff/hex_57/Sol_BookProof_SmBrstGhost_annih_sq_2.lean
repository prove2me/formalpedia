-- Prove2me | solution 2 for BookProof.SmBrstGhost.annih_sq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T10:24:51.404401+00:00
-- url     : https://prove2.me/submissions/106a0ea4-b06b-4fd1-93b0-7b6765cae2aa

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.annih_sq
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}
open BookProof.SmBrstGhost

theorem solution{N : ℕ} (i : Fin N) :
    (annih i : Module.End ℂ (FermiFock N)) * annih i = 0 := by
  ext ψ S
  simp [annih]
