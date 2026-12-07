-- Prove2me | Theorems.hex_19.hex_de.Thm_GlobalTheory_nonempty_crysBKFunctorOL_of_bhattScholze
-- name    : GlobalTheory.nonempty_crysBKFunctorOL_of_bhattScholze
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:41.509975+00:00
-- url     : https://prove2.me/theorems/19de9635-aaaf-5335-a171-2e411b93261d
-- title:
--   Global Theory: nonempty crys BKFunctor OL of bhatt Scholze
-- statement:
--   The Global Theory construction uses the nonempty crys BKFunctor OL of bhatt Scholze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyCrysBKFunctorOLOfBhattScholze.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyCrysBKFunctorOLOfBhattScholze.lean#L10-L15

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_67.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFullFaithfulnessLatticeMorphismStatement
import Definitions.hex_c5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystalStatement
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyCrysBKFunctorOLOfBhattScholze
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per
open GlobalTheory

theorem GlobalTheory.nonempty_crysBKFunctorOL_of_bhattScholze :
    GlobalTheory.Published.BhattScholzeCrystallineLattices → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] (P : LocPrime l) (AI : LocAinf l P), IsStd P AI → Nonempty (CrysBKFunctorOL a ϖ LL P) := by sorry
