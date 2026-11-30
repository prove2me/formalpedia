-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.GenPf.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:17.878264+00:00
-- url     : https://prove2.me/submissions/1e858097-c259-45ad-9d83-d60f9adf1e86

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.GenPf
theorem _root_.solution {tc sc N r H0 : ℕ} {S : ℤ} (hts : tc ≤ sc) (hs : (sc : ℤ) ≤ H0 + r + S)
    (h0 : H0 ≤ r) (hS : S ≤ (N : ℤ) * r) : tc ≤ 2 * ((N + 1) * r) := by
  have h1 : (tc : ℤ) ≤ sc := by exact_mod_cast hts
  have h2 : (H0 : ℤ) ≤ r := by exact_mod_cast h0
  have h3 : (0 : ℤ) ≤ (N : ℤ) * r := by positivity
  zify
  nlinarith
end Formalism.MainNotions.N.Ln34.GenPf
