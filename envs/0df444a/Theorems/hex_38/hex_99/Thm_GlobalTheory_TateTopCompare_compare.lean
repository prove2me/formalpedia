-- Prove2me | Theorems.hex_38.hex_99.Thm_GlobalTheory_TateTopCompare_compare
-- name    : GlobalTheory.TateTopCompare.compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:47:18.378756+00:00
-- url     : https://prove2.me/theorems/38996380-86f2-5f12-8e67-ca1b7b009d84
-- title:
--   Tate Top Compare: compare
-- statement:
--   The Tate Top Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L343-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L343-L351

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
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

theorem GlobalTheory.TateTopCompare.compare (D : D7) :
    (Formalism.MainNotions.LocalSituation.adm3 D ↔ TateLocalDualityDegreeTwoAll D) ∧
    (∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l),
      CoreClause (D.loc l) K LL ↔ TateLocalDualityDegreeTwoAt (D.loc l) K LL) ∧
    (TateLocalDualityDegreeTwoGood D ↔ ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL →
      CoreClause (D.loc l) K LL) ∧
    (Formalism.MainNotions.LocalSituation.adm3 D → TateLocalDualityDegreeTwoGood D) := by sorry
