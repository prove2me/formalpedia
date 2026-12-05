-- Prove2me | Theorems.hex_28.hex_83.Thm_PositivityTheory_ThKR_commute_of_good_position
-- name    : PositivityTheory.ThKR.commute_of_good_position
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:11.238332+00:00
-- url     : https://prove2.me/theorems/28831fc3-1812-5e7d-b62a-628b55ee0fc7
-- title:
--   Th KR: commute of good position
-- statement:
--   The Th KR construction uses the commute of good position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L241-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L241-L284

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_35.hex_05.Thm_GlobalTheory_Orb_continuous_infEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv continuous_infEmb)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem PositivityTheory.ThKR.commute_of_good_position (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
    {b : GAd σ J} (hb : b ∈ infPts σ J) {dX dY : Fin r → AF F ⊗[F] E}
    (hbX : (matHom _ σ J b).1 * adMat F X = adMat F X * diagonal dX)
    (hbY : (matHom _ σ J b).1 * adMat F Y = adMat F Y * diagonal dY)
    (hbV : ∀ z : Fin n → E, (Formalism.UG.cT (σ : E →+* E) X * J) *ᵥ z = 0 → (Formalism.UG.cT (σ : E →+* E) Y * J) *ᵥ z = 0 →
      (matHom _ σ J b).1 *ᵥ (fun i => inclR (F := F) (AF F) (z i)) = fun i => inclR (F := F) (AF F) (z i))
    {K : Subgroup (GAd σ J)} (hK : IsCompact (K : Set (GAd σ J))) (hG : GoodPosition σ J X Y K)
    {m : GAd σ J} (hm : m ∈ minPar σ J X) (hmK : m ∈ K) : b * m = m * b := by sorry
