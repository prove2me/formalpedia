-- Prove2me | Theorems.hex_44.hex_1a.Thm_GlobalTheory_LatBC_exists_bases
-- name    : GlobalTheory.LatBC.exists_bases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:39:46.231146+00:00
-- url     : https://prove2.me/theorems/441a7cfa-9082-5ad6-a67e-427c76f7dda7
-- title:
--   Lat BC: exists bases
-- statement:
--   The Lat BC construction uses the exists bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L148-L160

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.LatBC
variable {O K : Type} [CommRing O] [IsDomain O] [Field K] (φ : O →+* K) (N : ℕ)

theorem GlobalTheory.LatBC.exists_bases (hφ : Function.Injective φ) (ν : Fin N → ℕ) :
    ∃ (P : Type) (_ : Finite P) (BO : Module.Basis P O (dualWeyl O N N ν))
      (BK : Module.Basis P K (dualWeyl K N N ν)), ∀ p, dwMap φ N ν (BO p) = BK p := by sorry
