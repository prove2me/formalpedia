-- Prove2me | Theorems.hex_37.hex_31.Thm_GlobalTheory_EtaleExact_mem_map_C
-- name    : GlobalTheory.EtaleExact.mem_map_C
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:50:51.219848+00:00
-- url     : https://prove2.me/theorems/3731f57d-e5e1-5587-9d94-70b57cb53422
-- title:
--   Etale Exact: mem map C
-- statement:
--   The Etale Exact construction uses the mem map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L66-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L66-L78

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtaleExact

theorem GlobalTheory.EtaleExact.mem_map_C {O : Type} [CommRing O] (J : Ideal O) (hJ : J.FG) (f : PowerSeries O)
    (hf : ∀ k, PowerSeries.coeff k f ∈ J) : f ∈ J.map (PowerSeries.C : O →+* PowerSeries O) := by sorry
