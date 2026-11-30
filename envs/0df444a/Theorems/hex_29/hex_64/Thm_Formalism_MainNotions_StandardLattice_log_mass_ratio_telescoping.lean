-- Prove2me | Theorems.hex_29.hex_64.Thm_Formalism_MainNotions_StandardLattice_log_mass_ratio_telescoping
-- name    : Formalism.MainNotions.StandardLattice.log_mass_ratio_telescoping
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:01:24.935591+00:00
-- url     : https://prove2.me/theorems/2964964e-653a-5799-bda1-a9e9030bdc0c
-- title:
--   Standard Lattice: log mass ratio telescoping
-- statement:
--   The Standard Lattice construction uses the log mass ratio telescoping property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L30-L55

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.log_mass_ratio_telescoping (D : D7) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    letI := D.host.cmStar
    ∑ M ∈ Ico (k + 1) (k + n + 1), Real.log (ratioH D M) =
      (D.R.f : ℝ) * (Real.log (facProd (k + n)) - Real.log (facProd k)) +
      (D.R.f : ℝ) * ((n : ℝ) * k + (n : ℝ) * ((n : ℝ) + 1) / 2) * Real.log (D.host.v / Real.pi) -
      (D.R.f : ℝ) * ((n : ℝ) / 2) * Real.log (2 * D.host.v) +
      ∑ M ∈ Ico (k + 1) (k + n + 1), Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M) := by sorry
