-- Prove2me | Theorems.hex_19.hex_c3.Thm_PositivityTheory_ThKR_projArch_eq_one_of_unipMin
-- name    : PositivityTheory.ThKR.projArch_eq_one_of_unipMin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:38.512397+00:00
-- url     : https://prove2.me/theorems/19c31c82-fab9-536e-a5c7-48134b21e2c3
-- title:
--   Th KR: proj Arch eq one of unip Min
-- statement:
--   The Th KR construction uses the proj Arch eq one of unip Min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L191-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L191-L239

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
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

theorem PositivityTheory.ThKR.projArch_eq_one_of_unipMin (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
    {K : Subgroup (GAd σ J)} (hK : IsCompact (K : Set (GAd σ J))) {u : GAd σ J} (hu : u ∈ unipMin σ J X)
    (huK : u ∈ K) (w : InfinitePlace F) : projArch σ J w u = 1 := by sorry
