-- Prove2me | solution 1 for Liu2026.main_proj
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T14:42:15.699327+00:00
-- url     : https://prove2.me/submissions/3ea8f001-e671-41a6-8def-496501a318db

import Theorems.hex_22.hex_96.Thm_Liu2026_main_frame
import Theorems.hex_04.hex_06.Thm_Liu2026_frame_proj
import Theorems.hex_ba.hex_7d.Thm_Liu2026_scalarOn_pscalar
import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
open Liu2026

open Matrix


theorem solution (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (hn : m + 2 ≤ n) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsRankProj 2 P ∧ ∀ j, PScalar P (A j) := by
  obtain ⟨Q,hQ,h⟩ := main_frame m n A hA hn
  exact ⟨Q * Qᴴ,frame_proj n Q hQ,fun j => scalarOn_pscalar n Q (A j) (h j)⟩

