-- Prove2me | Theorems.hex_25.hex_d3.Thm_GlobalTheory_TrEll_RatEll_exists_cls_of_irreducible
-- name    : GlobalTheory.TrEll.RatEll.exists_cls_of_irreducible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:44:55.456488+00:00
-- url     : https://prove2.me/theorems/25d3279e-4ee5-55d2-834e-adc8c660c340
-- title:
--   Rat Ell: exists cls of irreducible
-- statement:
--   The Rat Ell construction uses the exists cls of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTorusClassOfIrreducibleCharpolyUnitary.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTorusClassOfIrreducibleCharpolyUnitary.lean#L26-L45

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryRationalDiagonalHomBijectiveStatement
import Definitions.hex_1e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharpolyUnitaryEqConjugateReciprocalStatement
import Definitions.hex_d3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdjoinRootLinearEquivOfCharpolyEqStatement
import Definitions.hex_23.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryTorusTraceFormOfHermitianStatement
import Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceFormStatement
import Definitions.hex_56.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitary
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
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RatEll

theorem GlobalTheory.TrEll.RatEll.exists_cls_of_irreducible : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → Function.Bijective (diagH σ J F) ∧ ∀ γ : GRat σ J, Irreducible γ.1.1.charpoly → ∃ P : PPol σ n, γ.1.1.charpoly = P.1 ∧ ∃ q, HasCls P F J (diagH σ J F γ) q := by sorry
