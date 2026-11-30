-- Prove2me | Theorems.hex_34.hex_a3.Thm_GlobalTheory_EtaleExact_eq_top_of_span_image
-- name    : GlobalTheory.EtaleExact.eq_top_of_span_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:50:22.22711+00:00
-- url     : https://prove2.me/theorems/34a3d9fd-a72e-5544-ae69-bb030f9b7479
-- title:
--   Etale Exact: eq top of span image
-- statement:
--   The Etale Exact construction uses the eq top of span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L13-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L13-L64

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

theorem GlobalTheory.EtaleExact.eq_top_of_span_image {E R D M : Type} [CommRing E] [CommRing R] [AddCommGroup D]
    [Module E D] [AddCommGroup M] [Module R M] [Module.Free E D] [Module.Finite E D]
    (io : E →+* R) (j : D →+ M) (hj : ∀ e x, j (e • x) = io e • j x)
    (hm : ∀ m : Ideal E, m.IsMaximal → m.map io ≠ ⊤)
    (hrank : Nontrivial R → Module.finrank E D = Module.finrank R M)
    (hspan : Submodule.span R (Set.range j) = ⊤)
    (N : Submodule E D) (hN : Submodule.span R (j '' (N : Set D)) = ⊤) : N = ⊤ := by sorry
