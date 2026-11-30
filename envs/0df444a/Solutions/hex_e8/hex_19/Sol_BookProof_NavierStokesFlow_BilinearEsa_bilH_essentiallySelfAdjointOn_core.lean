-- Prove2me | solution 1 for BookProof.NavierStokesFlow.BilinearEsa.bilH_essentiallySelfAdjointOn_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:23:56.698958+00:00
-- url     : https://prove2.me/submissions/04bad56b-1a73-4cc7-94b8-790e8c6d500d

-- Generated from ChapterNavierStokesBilinearEsa.lean — solution of BookProof.NavierStokesFlow.BilinearEsa.bilH_essentiallySelfAdjointOn_core
import Mathlib
import Definitions.hex_3d.hex_01.Def_ChapterNavierStokesBilinearEsa
import Theorems.hex_9f.hex_ee.Thm_BookProof_NavierStokesFlow_BilinearEsa_deficiencyTrivialAt_bilH
import Theorems.hex_5f.hex_6d.Thm_BookProof_NavierStokesFlow_HermiteFarisLavine_nsH_essentiallySelfAdjointOn_core
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.BilinearEsa



open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine

variable {J : Type*}

variable {J : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) :
    EssentiallySelfAdjointOn (lpFiniteModes (ℕ × J)) (bilH κ) :=
  ⟨deficiencyTrivialAt_bilH κ hκ Complex.I
        fun j => (nsH_essentiallySelfAdjointOn_core (hκ j)).1,
     deficiencyTrivialAt_bilH κ hκ (-Complex.I)
        fun j => (nsH_essentiallySelfAdjointOn_core (hκ j)).2⟩
