-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwB_delta_ker_3bdb029a41af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:54.111216+00:00
-- url     : https://prove2.me/submissions/c947a284-d901-4dfe-8dcc-9445b1ed9cb9

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Theorems.hex_ee.hex_cc.Thm_P2M_Formalism_BasicNotions_Examples__TwB_delta_eq_one_02d661e65c53

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
attribute [instance] RcgAt.grpRCG RcgAt.finRCG
open Formalism.BasicNotions.Examples₂.TwB
variable {R : Ranks} (H : Host R) (F : Type) [Field F] [NumberField F]
  {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
variable (dg : ∀ l : ℕ, DeltaGap H cc (pOf H l))
variable (l : ℕ) [hl : Fact l.Prime]
namespace Formalism.BasicNotions.Examples₂.TwB
theorem _root_.solution : (delta H F dg l).ker = (dOf H dg l).ker := by
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, delta_eq_one]
end Formalism.BasicNotions.Examples₂.TwB
