-- Prove2me | Theorems.hex_1f.hex_69.Thm_Formalism_L2_Col_GFamS_Ev_perCl_emb
-- name    : Formalism.L2.Col.GFamS.Ev.perCl_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T03:13:30.219113+00:00
-- url     : https://prove2.me/theorems/1f6978ef-b52e-5cb2-b2cb-446c34245959
-- title:
--   Ev: per Cl emb
-- statement:
--   The Ev construction uses the per Cl emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L308-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L308-L313

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_95.hex_9f.Thm_Formalism_L2_Col_GFam_Ev_perCl_emb
import Theorems.hex_6f.hex_4f.Thm_Formalism_L2_Col_GSD_Ev_perCl_emb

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)

theorem Formalism.L2.Col.GFamS.Ev.perCl_emb (h : F.Ok) {ι : Type} [Fintype ι] (ℓ : F.Cl → ι → (F.V →ₛₗ[σ] ℂ)) (φ : F.Forms) (z : ι → ℂ) :
    E.perCl h ℓ (E.emb φ) z = (letI := h.fintypeCl
      ∑ c : F.Cl, ((Nat.card (MulAction.stabilizer (F.G c.1) (F.rep c)) : ℕ) : ℂ)⁻¹ *
        ∑ a, z a * ℓ c a (F.valAt φ c)) := by sorry
