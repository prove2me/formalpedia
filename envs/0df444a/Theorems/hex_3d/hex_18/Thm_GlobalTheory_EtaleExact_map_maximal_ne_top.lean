-- Prove2me | Theorems.hex_3d.hex_18.Thm_GlobalTheory_EtaleExact_map_maximal_ne_top
-- name    : GlobalTheory.EtaleExact.map_maximal_ne_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:32:50.798132+00:00
-- url     : https://prove2.me/theorems/3d1896a7-9279-4e81-8c66-9e553e53a57e
-- title:
--   Etale Exact: map maximal ne top
-- statement:
--   The Etale Exact construction uses the map maximal ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L121-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L121-L201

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

theorem GlobalTheory.EtaleExact.map_maximal_ne_top {O E R : Type} [CommRing O] [IsNoetherianRing O] [CommRing E]
    [CommRing R] (n : ℕ) [NeZero n] (p : ℕ) (hO : ∀ c : O, IsUnit c ∨ ∃ k : ℕ, (p : O) ∣ c ^ k)
    (a : LetA O n →+* E) (hπ : IsUnit (a letπ)) [IsAdicComplete (Ideal.span {(p : E)}) E]
    (hd : ∀ x : E, ∃ (f : LetA O n) (r : ℕ), x * a (letπ ^ r) - a f ∈ Ideal.span {(p : E)})
    (io : E →+* R) (hio : Function.Injective io)
    (hsep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (m : Ideal E) (hm : m.IsMaximal) : m.map io ≠ ⊤ := by sorry
