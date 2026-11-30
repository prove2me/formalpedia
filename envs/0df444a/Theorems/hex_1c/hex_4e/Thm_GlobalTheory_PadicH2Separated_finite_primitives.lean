-- Prove2me | Theorems.hex_1c.hex_4e.Thm_GlobalTheory_PadicH2Separated_finite_primitives
-- name    : GlobalTheory.PadicH2Separated.finite_primitives
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T18:39:33.711776+00:00
-- url     : https://prove2.me/theorems/1c4ed4a5-fe8d-487f-bec4-30077fd90f45
-- title:
--   Padic H2 Separated: finite primitives
-- statement:
--   The Padic H2 Separated construction uses the finite primitives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicCoboundaryOfDivisible.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicCoboundaryOfDivisible.lean#L52-L65

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicH2Separated

theorem GlobalTheory.PadicH2Separated.finite_primitives {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [Finite M] (rho : Representation R G M) [Finite (H1 rho)]
    (z : G × G → M) : {β : G → M | Continuous β ∧ d1 rho β = z}.Finite := by sorry
