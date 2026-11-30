-- Prove2me | Theorems.hex_2a.hex_39.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_absorb
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_absorb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:19.650213+00:00
-- url     : https://prove2.me/theorems/2a39e19d-2709-53b1-b4b2-651354f443d6
-- title:
--   Witt Frame Localiser Orders: bc absorb
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc absorb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4352-L4456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4352-L4456

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_absorb (hrk : r ≤ k) (c' o mu la L : ℕ)
    (hDl : ∀ j : ℕ, bc_IT Fr (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))))
    (hDD : bc_IT Fr (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)))
    (hD1 : ∀ v : TV n' k, IsNormal r v → v.1 ∈ Fr.TT →
      C (algebraMap O (KK O) w) * X v * subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1) ∈
        AddSubmonoid.closure (bc_agen w Fr Q g 1 0))
    (i a : ℕ) (hL : L = i + a) {Hh : PP} (hh : bc_IT Fr Hh)
    (hmu : (2 * Q + 1) * (o + c' - 1 - L) ≤ mu) (hla : o + c' - 1 - L ≤ la)
    (β : ℕ → ℕ) (hβ : ∀ j : ℕ, β j = alpha p Fr k (j : ℤ) * c') {γ : PP}
    (hγ : γ ∈ bc_gen w Fr Q g (fun j : ℕ => subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) (a, β) 1) :
    bc_Phi w Fr Q g hrk c' o mu la L (C (algebraMap O (KK O) (w ^ i)) * γ *
      (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g j)) ^ la) *
      subst p n' O w n' r g (DtopProd p n' O Fr hrk g mu) * Hh) := by sorry
