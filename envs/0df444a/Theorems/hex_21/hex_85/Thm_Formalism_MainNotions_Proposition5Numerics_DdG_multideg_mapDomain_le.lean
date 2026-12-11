-- Prove2me | Theorems.hex_21.hex_85.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_multideg_mapDomain_le
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.multideg_mapDomain_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:46:32.656386+00:00
-- url     : https://prove2.me/theorems/21858fa3-15f5-598e-ac18-a698184ffd4c
-- title:
--   Dd G: multideg map Domain le
-- statement:
--   The Dd G construction uses the multideg map Domain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L36-L45

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG

theorem Formalism.MainNotions.Proposition5Numerics.DdG.multideg_mapDomain_le {α β : Type} {n : ℕ} (g : α → β) (mo : α × Fin n →₀ ℕ) (b : β) (a0 : α)
    (hU : ∀ a, g a = b → a = a0) :
    multideg (Finsupp.mapDomain (fun v : α × Fin n => (g v.1, v.2)) mo) b ≤ ∑ c, mo (a0, c) := by sorry
