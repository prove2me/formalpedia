-- Prove2me | Theorems.hex_00.hex_9f.Thm_GlobalTheory_CharValCompare_standard_rank_one_lattice_of_det
-- name    : GlobalTheory.CharValCompare.standard_rank_one_lattice_of_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:01:42.158555+00:00
-- url     : https://prove2.me/theorems/009f09d9-e41c-5103-a6c1-8321b2eb8f83
-- title:
--   Char Val Compare: standard rank one lattice of det
-- statement:
--   The Char Val Compare construction uses the standard rank one lattice of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StandardRankOneLatticeOfLocal.lean#L397-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StandardRankOneLatticeOfLocal.lean#L397-L402

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.CharValCompare.standard_rank_one_lattice_of_det {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (h : ordDet P N = 0) : localization₂ P.asIdeal (lat1 (detI N)) = stdAt E 1 P := by sorry
