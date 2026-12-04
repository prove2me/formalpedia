-- Prove2me | Theorems.hex_0d.hex_95.Thm_GlobalTheory_Cyc_InvBasis_isUnit_det
-- name    : GlobalTheory.Cyc.InvBasis.isUnit_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:51:34.016979+00:00
-- url     : https://prove2.me/theorems/0d95fa0e-c18c-5b57-88a1-6375dbe44e9b
-- title:
--   Inv Basis: is Unit det
-- statement:
--   The Inv Basis construction uses the is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L139-L142

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis

theorem GlobalTheory.Cyc.InvBasis.isUnit_det {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R⟦X⟧)
    (hA : A.map constantCoeff = 1) : IsUnit A.det := by sorry
