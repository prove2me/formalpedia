-- Prove2me | Theorems.hex_2d.hex_05.Thm_Formalism_L2_Col_nz_stab_perm
-- name    : Formalism.L2.Col.nz_stab_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:34.275152+00:00
-- url     : https://prove2.me/theorems/2d05a2bf-f24d-5ce7-9317-882a16cd1182
-- title:
--   Col: nz stab perm
-- statement:
--   The Col construction uses the nz stab perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L327-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L327-L418

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.nz_stab_perm (hX : X.Ok) (pos : Equiv.Perm (Fin n)) {r : ℕ} (bl : List ℕ) (i0 : Fin n) (hi : i0.val < r)
    (w1 w2 : SG) (hne : w2 ≠ w1) {g1 g2 : ℕ} (hg1 : g1.Prime) (hg2 : g2.Prime)
    (hgw1 : (g1 : 𝓞 X.E) ∈ w1.1.asIdeal) (hgw2 : (g2 : 𝓞 X.E) ∈ w2.1.asIdeal) (hb1 : 2 * X.f + 1 < g1)
    (hb2 : 2 * X.f + 1 < g2) (γ : UF X.E n) (h : GLG X.E n SG) (h2 : h w2 ∈ uniUT n _ r bl)
    (h1 : h w1 ∈ blockUT n _ r bl) (e : (γ, h) • nzPt (nzFr pos i0 hi w1) = nzPt (nzFr pos i0 hi w1)) :
    ∃ s : Equiv.Perm (Fin n), (∀ b : Fin n, b.val < r → s b = b) ∧
      (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) ∧
      ufGL X.E n γ = permGL X.E (pos * s * pos⁻¹) ∧ ∀ w, h w = permGL _ s := by sorry
