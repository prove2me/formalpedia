-- Prove2me | Theorems.hex_14.hex_37.Thm_Formalism_L2_Col_nz_rhoV_perm
-- name    : Formalism.L2.Col.nz_rhoV_perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:44:06.780461+00:00
-- url     : https://prove2.me/theorems/1437edb6-6c59-5b07-8952-3beb8c9adc1d
-- title:
--   Col: nz rho V perm
-- statement:
--   The Col construction uses the nz rho V perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L307-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L307-L312

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {E : Type} [Field E] (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K)

theorem Formalism.L2.Col.nz_rhoV_perm (lam : ι → DomWeight n) (s : Equiv.Perm (Fin n)) (h1 : ∀ τ x, (lam τ).w (s x) = (lam τ).w x)
    (h2 : ∀ x, s x ≠ x → Even (∑ τ, (lam τ).w x)) :
    rhoV emb lam (permGL E s) (nzExt K lam) = nzExt K lam := by sorry
