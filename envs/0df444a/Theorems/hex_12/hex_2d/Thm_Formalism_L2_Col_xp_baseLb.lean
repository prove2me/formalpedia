-- Prove2me | Theorems.hex_12.hex_2d.Thm_Formalism_L2_Col_xp_baseLb
-- name    : Formalism.L2.Col.xp_baseLb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:53:53.272958+00:00
-- url     : https://prove2.me/theorems/122dad16-5de9-576c-ba2b-240d6a2cd080
-- title:
--   Col: xp base Lb
-- statement:
--   The Col construction uses the xp base Lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpX.lean#L18-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpX.lean#L18-L63

import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
import Definitions.hex_19.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedXpX
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.xp_baseLb {N n : ℕ} (hN : N = n + 1) [NeZero N] [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (hB : BasePi ST π) :
    baseLb E N ST = (baseLb E n ∅).map ((padL E n N).restrictScalars (𝓞 E)) ⊔
      Submodule.span (𝓞 E) {(Pi.single (lastIdx N) (algebraMap (𝓞 E) E π) : Fin N → E)} := by sorry
