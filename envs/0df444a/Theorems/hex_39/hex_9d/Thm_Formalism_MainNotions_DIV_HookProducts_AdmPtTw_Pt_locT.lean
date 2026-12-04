-- Prove2me | Theorems.hex_39.hex_9d.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_Pt_locT
-- name    : Formalism.MainNotions.DIV.HookProducts.AdmPtTw.Pt_locT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:28:59.634156+00:00
-- url     : https://prove2.me/theorems/399dfb6c-c0b7-520f-8826-ef63fd314337
-- title:
--   Adm Pt Tw: Pt loc T
-- statement:
--   The Adm Pt Tw construction uses the Pt loc T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L72-L79

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem Formalism.MainNotions.DIV.HookProducts.AdmPtTw.Pt_locT (P : PendTw D T u μ) (h4 : ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.IsBr (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) (P.br τ))
    (hPF : ∀ φ ∈ (T.fm u μ).Fi D.R.m, PtT D u μ φ ∈ (T.fm u μ).ptC) (w : D.what₂.places.Pl) :
    ∀ x ∈ (T.fm u μ).S D.R.m w,
      ∃ y ∈ (T.fm u μ).SP w, (T.fm u μ).ptEmb y = PtT D u μ ((T.fm u μ).emb D.R.m x) := by sorry
