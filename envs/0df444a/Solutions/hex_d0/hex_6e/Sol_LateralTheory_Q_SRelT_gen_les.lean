-- Prove2me | solution 1 for LateralTheory.Q.SRelT.gen_les
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:29.031248+00:00
-- url     : https://prove2.me/submissions/09d678ec-ca42-4350-8243-30e28720cf80

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_02.hex_5a.Thm_LateralTheory_Q_SRelT_gen_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
variable {k G : Type} [CommRing k] [Group G]
namespace LateralTheory.Q.SRelT
theorem _root_.solution (S : ShortComplex (Rep k G)) (h : S.ShortExact) (n : ℕ) {a b : ℕ}
    (h1 : Gen (groupHomology S.X₂ (n + 1)) a) (h3 : Gen (groupHomology S.X₁ n) b) :
    Gen (groupHomology S.X₃ (n + 1)) (a + b) :=
  gen_exact _ (mapShortComplex₃_exact h (i := n + 1) (j := n) rfl) h1 h3
end LateralTheory.Q.SRelT
