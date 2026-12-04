-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.tate_h2_iff_finite_extensions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:18:51.31516+00:00
-- url     : https://prove2.me/submissions/1c224dca-26e5-4d30-b7d5-d336d10c31a2

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_5a.hex_59.Thm_GlobalTheory_TateTopCompare_mem_range_iff
import Theorems.hex_52.hex_3c.Thm_GlobalTheory_TateTopCompare_exists_finExt
import Theorems.hex_61.hex_81.Thm_GlobalTheory_TateTopCompare_clause_iff
import Theorems.hex_75.hex_9f.Thm_GlobalTheory_TateTopCompare_coreClause_iff
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)
namespace GlobalTheory.TateTopCompare
theorem _root_.solution : LocalTateTopDegree (P.PD K) ↔ ∀ LL : FinExt l, TateLocalDualityDegreeTwoAt P K LL := by
  constructor
  · intro h LL
    exact (coreClause_iff P K LL).1
      (h ↥LL.1 ↥(OL LL) (GlobalTheory.LocalIntegers.good_integers l LL).1)
  · intro h LL _ _ _ O _ _ hO L1 hL
    haveI := hO.2.1
    obtain ⟨L', ⟨φ⟩⟩ := exists_finExt (l := l) LL
    obtain ⟨_, -, hfr⟩ := hO.1
    exact (clause_iff P K (IsFractionRing.injective O LL) L' φ (mem_range_iff hO L' φ) L1 hL).2
      (h L')
end GlobalTheory.TateTopCompare
