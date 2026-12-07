-- Prove2me | Theorems.hex_3a.hex_9e.Thm_GlobalTheory_BK_TorsFree_norm_coeff_le_one_of_mul
-- name    : GlobalTheory.BK.TorsFree.norm_coeff_le_one_of_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:05.749678+00:00
-- url     : https://prove2.me/theorems/3a9eef46-a134-5cb1-a929-3e3e52229655
-- title:
--   Tors Free: norm coeff le one of mul
-- statement:
--   The Tors Free construction uses the norm coeff le one of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokernelTorsionFreeOfBoundedLeftInverse.lean#L15-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokernelTorsionFreeOfBoundedLeftInverse.lean#L15-L80

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelTorsionFreeOfBoundedLeftInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.TorsFree
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.TorsFree.norm_coeff_le_one_of_mul {x g : K⟦X⟧} (hx : ∃ B : ℝ, ∀ n, ‖coeff n x‖ ≤ B)
    (hg : ∀ n, ‖coeff n g‖ ≤ 1) (hg1 : ∃ n, ‖coeff n g‖ = 1) (hgx : ∀ n, ‖coeff n (g * x)‖ ≤ 1) :
    ∀ n, ‖coeff n x‖ ≤ 1 := by sorry
