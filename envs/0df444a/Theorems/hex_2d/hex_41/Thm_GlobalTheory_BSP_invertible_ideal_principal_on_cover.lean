-- Prove2me | Theorems.hex_2d.hex_41.Thm_GlobalTheory_BSP_invertible_ideal_principal_on_cover
-- name    : GlobalTheory.BSP.invertible_ideal_principal_on_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:14.044731+00:00
-- url     : https://prove2.me/theorems/2d413ff0-a07c-5900-a284-583a8d143509
-- title:
--   BSP: invertible ideal principal on cover
-- statement:
--   The BSP construction uses the invertible ideal principal on cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvertibleIdealPrincipalOnZariskiCover.lean#L31-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvertibleIdealPrincipalOnZariskiCover.lean#L31-L50

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvertibleIdealPrincipalOnZariskiCover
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
open GlobalTheory.BSP.ZarPrincipal

theorem GlobalTheory.BSP.invertible_ideal_principal_on_cover :
    ∀ (A : Type) [CommRing A] (I : Ideal A), Module.Invertible A ↥I → ∃ (n : ℕ) (s t : Fin n → A),
      Ideal.span (Set.range s) = ⊤ ∧ ∀ i, t i ∈ I ∧ ∀ x ∈ I, ∃ c, s i * x = c * t i := by sorry
