-- Prove2me | Theorems.hex_45.hex_08.Thm_Formalism_MainNotions_S_Pv_HH_prod_max_Gz_inv_le
-- name    : Formalism.MainNotions.S.Pv.HH.prod_max_Gz_inv_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:12.720779+00:00
-- url     : https://prove2.me/theorems/4508d6a1-5cbe-5cdc-a765-a3c17e9f1fa2
-- title:
--   HH: prod max Gz inv le
-- statement:
--   The HH construction uses the prod max Gz inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/ProdMaxGzInvLe.lean#L148-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/ProdMaxGzInvLe.lean#L148-L209

import Definitions.hex_6a.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_OneLeProdMax
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.S.Pv.HH.prod_max_Gz_inv_le {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F' : FlagU D u') (hγ : Gval (lf D F0) F' ∈ intS D) (hγ0 : Gval (lf D F0) F' ≠ 0)
    {b C β : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hβ : 1 ≤ β) (hT : ((Tu D u : ℕ) : ℝ) ≤ β)
    (hT' : ((Tu D u' : ℕ) : ℝ) ≤ β) (hr : 1 ≤ D.R.rS) :
    ∏ τ, max 1 (Cnt.Gz D (Tu D u) (Tu D u') (ZhatL (lf D F0) F') τ)⁻¹ ≤
      (R1 D ^ 2) ^ D.R.f * (R1 D ^ 2) ^ D.R.f * Gbd D b C β (ZhatL (lf D F0) F') := by sorry
