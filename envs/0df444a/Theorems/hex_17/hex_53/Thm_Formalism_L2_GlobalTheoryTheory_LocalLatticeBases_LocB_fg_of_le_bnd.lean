-- Prove2me | Theorems.hex_17.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_fg_of_le_bnd
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.fg_of_le_bnd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:03:24.176599+00:00
-- url     : https://prove2.me/theorems/175312f9-4915-4c7b-9ecf-7a31c4f8e330
-- title:
--   Loc B: fg of le bnd
-- statement:
--   The Loc B construction uses the fg of le bnd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L311-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean#L311-L324

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.fg_of_le_bnd {L : Submodule (𝓞 K) (Fin n → K)} {d : 𝓞 K} (hd : d ≠ 0) (h : L ≤ bnd d) : L.FG := by sorry
