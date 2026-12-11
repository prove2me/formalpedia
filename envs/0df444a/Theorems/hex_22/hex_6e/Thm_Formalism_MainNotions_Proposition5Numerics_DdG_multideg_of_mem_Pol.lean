-- Prove2me | Theorems.hex_22.hex_6e.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_multideg_of_mem_Pol
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.multideg_of_mem_Pol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:45:08.124674+00:00
-- url     : https://prove2.me/theorems/226e8728-cb7a-501e-a071-9f94d1aa8506
-- title:
--   Dd G: multideg of mem Pol
-- statement:
--   The Dd G construction uses the multideg of mem Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L62-L69

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial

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

theorem Formalism.MainNotions.Proposition5Numerics.DdG.multideg_of_mem_Pol {R : Type} [CommRing R] [Nontrivial R] {ι : Type} {n : ℕ} {dd : ι → ℕ}
    {E : ι × Fin n →₀ ℕ} (h : monomial E (1 : R) ∈ Pol R n dd) (i : ι) : multideg E i = dd i := by sorry
