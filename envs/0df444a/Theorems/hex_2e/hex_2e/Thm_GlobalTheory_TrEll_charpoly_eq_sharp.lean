-- Prove2me | Theorems.hex_2e.hex_2e.Thm_GlobalTheory_TrEll_charpoly_eq_sharp
-- name    : GlobalTheory.TrEll.charpoly_eq_sharp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:44:29.524199+00:00
-- url     : https://prove2.me/theorems/2e2e66d9-99ed-5b06-bcc1-533588348afa
-- title:
--   Tr Ell: charpoly eq sharp
-- statement:
--   The Tr Ell construction uses the charpoly eq sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharpolyUnitaryEqConjugateReciprocal.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharpolyUnitaryEqConjugateReciprocal.lean#L11-L43

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharpolyUnitaryEqConjugateReciprocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TrEll

theorem GlobalTheory.TrEll.charpoly_eq_sharp (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (hJ : J.det ≠ 0) (γ : GRat σ J) :
    γ.1.1.charpoly = sharp σ n γ.1.1.charpoly := by sorry
