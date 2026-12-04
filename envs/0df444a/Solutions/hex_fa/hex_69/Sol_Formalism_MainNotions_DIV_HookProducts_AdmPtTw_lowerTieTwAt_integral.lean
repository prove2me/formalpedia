-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.AdmPtTw.lowerTieTwAt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:07.50714+00:00
-- url     : https://prove2.me/submissions/653891ae-305c-4f06-9282-6644b5cc8e15

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_af.hex_75.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_PRat_ofT
import Theorems.hex_a5.hex_93.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_Pt_integralT
import Theorems.hex_ab.hex_6a.Thm_Formalism_L2_Ker_brOneIsBr
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_product_first_zeroth_parts_interlaceTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPtTw
theorem _root_.solution (h : LowerTieTwAt D T u μ) : ∃ hr : (T.fm u μ).PRat, (T.fm u μ).PtilIntegral hr := by
  obtain ⟨hz, hI, P, hP⟩ := h
  have h4 : ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.IsBr (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) (P.br τ) := fun τ => by
    rw [hP τ]; exact brOneIsBr D u τ (interlaceTr D u hI τ)
  exact ⟨PRat_ofT P h4 hz, Pt_integralT P h4 hz _⟩
end Formalism.MainNotions.DIV.HookProducts.AdmPtTw
