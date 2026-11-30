-- Prove2me | Theorems.hex_22.hex_d0.Thm_Formalism_MainNotions_ThetaNormsAndLinks_pow_mul_SI
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.pow_mul_SI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:48.98049+00:00
-- url     : https://prove2.me/theorems/22d0a960-a0b1-5c61-88b6-d8b90c4b91f1
-- title:
--   Theta Norms And Links: pow mul SI
-- statement:
--   The Theta Norms And Links construction uses the pow mul SI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L667-L680
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L667-L680

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (W : WeightAlgebra.PJ D B P j)

theorem Formalism.MainNotions.ThetaNormsAndLinks.pow_mul_SI {w w' : WeightFamilies.Wt D j} {N : Submodule (𝓞 B.KO) (B.Cusp j w)}
    {N' : Submodule (𝓞 B.KO) (B.Cusp j w')} (hN : N ≤ B.Mlat j w) (hN' : N' ≤ B.Mlat j w') (n : ℕ) :
    ∀ f ∈ W.emb w N ^ n * W.emb w' N', f ∈ SI W := by sorry
