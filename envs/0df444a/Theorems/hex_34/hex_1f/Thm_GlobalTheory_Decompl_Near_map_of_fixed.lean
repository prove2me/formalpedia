-- Prove2me | Theorems.hex_34.hex_1f.Thm_GlobalTheory_Decompl_Near_map_of_fixed
-- name    : GlobalTheory.Decompl.Near.map_of_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:37:58.600153+00:00
-- url     : https://prove2.me/theorems/341f6b5c-020a-55dd-992a-120d5fa3debb
-- title:
--   Near: map of fixed
-- statement:
--   The Near construction uses the map of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittCompletePiAdicModEll.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittCompletePiAdicModEll.lean#L20-L24

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_7f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisFixedLiftOfFixedModPrimeStatement
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepCompleteStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl
variable {A R : Type} [CommRing A] [CommRing R] {ι : A →+* R} {p : ℕ} {t : R}

theorem GlobalTheory.Decompl.Near.map_of_fixed (g : R →+* R) (hg : ∀ a, ∃ b, ι b = g (ι a)) (ht : g t = t) {m : ℕ}
    {x : R} (hx : Near ι p t m x) : Near ι p t m (g x) := by sorry
