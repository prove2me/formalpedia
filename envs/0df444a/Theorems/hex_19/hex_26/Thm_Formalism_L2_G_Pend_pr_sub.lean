-- Prove2me | Theorems.hex_19.hex_26.Thm_Formalism_L2_G_Pend_pr_sub
-- name    : Formalism.L2.G.Pend.pr_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:43.879435+00:00
-- url     : https://prove2.me/theorems/1926570c-0886-4167-a054-441051edd659
-- title:
--   Pend: pr sub
-- statement:
--   The Pend construction uses the pr sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L214-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L214-L280

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)

theorem Formalism.L2.G.Pend.pr_sub (Gd : (σ →₀ ℕ) → Prop) [DecidablePred Gd]
    (hGd : ∀ m n, coeff n (aeval (linP fun x y => algebraMap K S (Lk x y)) (monomial m (1 : S))) ≠ 0 → (Gd n ↔ Gd m))
    (Q : MvPolynomial σ S) (f : MvPowerSeries σ K) :
    pr Gd Q (MvPowerSeries.subst (linS Lk) f) = pr Gd (aeval (linT fun x y => algebraMap K S (Lk x y)) Q) f := by sorry
