-- Prove2me | Theorems.hex_09.hex_f6.Thm_UpperTheory_V_AlgebraTools_SplitAlg_hom_ext
-- name    : UpperTheory.V.AlgebraTools.SplitAlg.hom_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:08.814926+00:00
-- url     : https://prove2.me/theorems/09f6edfd-08af-4454-9e23-1643f534c727
-- title:
--   Split Alg: hom ext
-- statement:
--   The Split Alg construction uses the hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TopNilDefs.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TopNilDefs.lean#L85-L90

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
open Polynomial
variable {R : Type} [CommRing R] (P : R[X]) (n : ℕ)

theorem UpperTheory.V.AlgebraTools.SplitAlg.hom_ext {A : Type} [CommRing A] [Algebra R A] {f g : SplitAlg P n →ₐ[R] A}
    (h : ∀ i, f (SplitAlg.root P n i) = g (SplitAlg.root P n i)) : f = g := by sorry
