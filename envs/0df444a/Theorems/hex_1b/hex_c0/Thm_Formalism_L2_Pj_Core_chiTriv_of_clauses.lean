-- Prove2me | Theorems.hex_1b.hex_c0.Thm_Formalism_L2_Pj_Core_chiTriv_of_clauses
-- name    : Formalism.L2.Pj.Core.chiTriv_of_clauses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:43.931808+00:00
-- url     : https://prove2.me/theorems/1bc05299-345f-58f2-bd2c-3ea44074a22c
-- title:
--   Core: chi Triv of clauses
-- statement:
--   The Core construction uses the chi Triv of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L119-L124

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Pj.Core
variable {D : D7} (T : Core D)

theorem Formalism.L2.Pj.Core.chiTriv_of_clauses (hunf : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → IsUnf (T.U j σ))
    (hR : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → RdInvG (T.U j σ))
    (hS : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → SecGen (T.U j σ)) :
    ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → ∀ a n, Dom a n → ∀ k, ∀ γ ∈ ((T.U j σ).X k).Γ,
      ((T.U j σ).X k).χ (laU (T.U j σ) a n k) γ = 1 := by sorry
