-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwB_delta_eq_one_02d661e65c53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:56.368951+00:00
-- url     : https://prove2.me/submissions/25fad3b2-beb7-4758-bcbc-3a37b2c98813

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Theorems.hex_01.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__LB_muHom_injective_69240724cc49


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
theorem _root_.solution (σ : Formalism.ConjugateSelfDual.G H.E Ω) : delta H F dg l σ = 1 ↔ dOf H dg l σ = 1 := by
  show muHom _ _ _ (dOf H dg l σ) = 1 ↔ _
  rw [← map_one (muHom (LLf H F dg l) (zeta_prim H dg l) (zeta_mem H F dg l))]
  exact (muHom_injective _ _ _).eq_iff
end Formalism.BasicNotions.Examples₂.TwB
