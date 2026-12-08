-- Prove2me | Theorems.hex_1a.hex_3c.Thm_Formalism_L2_Col_vn_pairS
-- name    : Formalism.L2.Col.vn_pairS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:44:16.273702+00:00
-- url     : https://prove2.me/theorems/1a3cdda9-ab4c-5881-bed3-f76ba13aa6e0
-- title:
--   Col: vn pair S
-- statement:
--   The Col construction uses the vn pair S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L32-L53

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.vn_pairS (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (o : Frames (gramC J (embAt s emb))) (ho : ∀ τ, (o.1 τ)ᴴ * gramC J (embAt s emb) τ * o.1 τ = 1) (F F' : VV K lam) :
    ∑ i, ∑ j, starRingEnd ℂ (s ((bVV K lam).repr F i)) * s (pairVr emb lam J (bVV K lam i) (bVV K lam j)) *
        s ((bVV K lam).repr F' j) =
      ((∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf lam τ) : ℝ) : ℂ) *
        nfAll lam (Formalism.GradedWeylDivisibility.blockAct ℂ o.1 (MvPolynomial.map s F'.1)) (Formalism.GradedWeylDivisibility.blockAct ℂ o.1 (MvPolynomial.map s F.1)) := by sorry
