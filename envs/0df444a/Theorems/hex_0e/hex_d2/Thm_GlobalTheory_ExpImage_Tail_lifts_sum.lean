-- Prove2me | Theorems.hex_0e.hex_d2.Thm_GlobalTheory_ExpImage_Tail_lifts_sum
-- name    : GlobalTheory.ExpImage.Tail.lifts_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:58:24.550024+00:00
-- url     : https://prove2.me/theorems/0ed2d545-ff28-54fc-8ace-d1c9fcd0f89e
-- title:
--   Tail: lifts sum
-- statement:
--   The Tail construction uses the lifts sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationLiftAinf.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationLiftAinf.lean#L49-L53

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_25.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAndEventuallySubMemLatStatement
import Definitions.hex_9c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfMuFrobeniusEquationSolvableAndTendstoStatement
import Definitions.hex_74.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLatticeStatement
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootPowSubZetaExpMemFiltrationStatement
import Definitions.hex_7e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOneStatement
import Definitions.hex_6c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationLiftAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.Tail
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l}

theorem GlobalTheory.ExpImage.Tail.lifts_sum {ι : Type} (T : Finset ι) (w : ι → Ainf l) (c : ι → ↥(K0 K))
    (h : ∀ i ∈ T, Lifts AI K (w i) (c i)) : Lifts AI K (∑ i ∈ T, w i) (∑ i ∈ T, c i) := by sorry
