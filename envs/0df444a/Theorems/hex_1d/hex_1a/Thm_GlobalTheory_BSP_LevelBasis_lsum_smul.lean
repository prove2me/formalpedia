-- Prove2me | Theorems.hex_1d.hex_1a.Thm_GlobalTheory_BSP_LevelBasis_lsum_smul
-- name    : GlobalTheory.BSP.LevelBasis.lsum_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:28:27.146711+00:00
-- url     : https://prove2.me/theorems/1d1a6754-ed41-5def-b9c1-eb2710172f5e
-- title:
--   Level Basis: lsum smul
-- statement:
--   The Level Basis construction uses the lsum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicTopologicalBasisOfLevelBases.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicTopologicalBasisOfLevelBases.lean#L23-L27

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_ac.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfLevelBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LevelBasis
variable {A L Q : Type} [CommRing A] [CommRing L] [CommRing Q] (s : A →+* L) (i : L →+* Q) (J : Ideal A)
  {ι : Type} (m : ι → L)

theorem GlobalTheory.BSP.LevelBasis.lsum_smul (a : A) (c : ι →₀ A) : lsum s m (a • c) = s a * lsum s m c := by sorry
