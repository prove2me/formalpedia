-- Prove2me | Theorems.hex_45.hex_f9.Thm_Formalism_L2_Col_lamXmsym_eq_lamSym
-- name    : Formalism.L2.Col.lamXmsym_eq_lamSym
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:33.015577+00:00
-- url     : https://prove2.me/theorems/45f929d6-ee4d-595a-bf8c-38519ed822df
-- title:
--   Col: lam Xmsym eq lam Sym
-- statement:
--   The Col construction uses the lam Xmsym eq lam Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L237-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L237-L241

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K]

theorem Formalism.L2.Col.lamXmsym_eq_lamSym (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k rS t m : ℕ} (ht : 0 < t)
    (hn : k + 2 * rS + 1 + m * t ≤ n) (h : k + 2 * rS + 1 ≤ n) (M : ↥(HXmsym κ n k (k + 2 * rS + 1) t m rS h)) :
    σ₀ ((lamXmsym ψ χ n k (k + 2 * rS + 1) t m rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamSym (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) k rS t m ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by sorry
