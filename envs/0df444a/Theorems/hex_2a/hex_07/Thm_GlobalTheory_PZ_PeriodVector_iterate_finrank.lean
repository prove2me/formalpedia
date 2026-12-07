-- Prove2me | Theorems.hex_2a.hex_07.Thm_GlobalTheory_PZ_PeriodVector_iterate_finrank
-- name    : GlobalTheory.PZ.PeriodVector.iterate_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:55.196921+00:00
-- url     : https://prove2.me/theorems/2a073451-26f1-56ac-830c-bbbd621621e6
-- title:
--   Period Vector: iterate finrank
-- statement:
--   The Period Vector construction uses the iterate finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L169-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L169-L180

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {F E K B : Type} [Field F] [Field E] [Field K] [CommRing B] [Algebra F E] [Algebra F K] [Algebra E K]
  [IsScalarTower F E K] [Algebra F B] [Algebra E B] [IsScalarTower F E B]

theorem GlobalTheory.PZ.PeriodVector.iterate_finrank [FiniteDimensional F E] (σ : E →ₐ[F] E)
    (hσ : Function.Bijective σ) (hfix : ∀ x, σ x = x → ∃ c : F, algebraMap F E c = x) (c : E) :
    (σ ^ Module.finrank F E) c = c := by sorry
