-- Prove2me | Theorems.hex_36.hex_a2.Thm_P2M_Formalism_L2_Col_mtilde_finrank_pos__fb9a55f9c2ae
-- name    : P2M_Formalism_L2_Col_mtilde_finrank_pos__fb9a55f9c2ae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:35:54.58318+00:00
-- url     : https://prove2.me/theorems/36a2bdf6-3aa2-5f2e-b484-39db65cfbfeb
-- title:
--   P2 M Formalism L2 Col mtilde finrank pos  fb9a55f9c2ae: P2 M Formalism L2 Col mtilde finrank pos  fb9a55f9c2ae
-- statement:
--   The P2 M Formalism L2 Col mtilde finrank pos  fb9a55f9c2ae construction uses the P2 M Formalism L2 Col mtilde finrank pos  fb9a55f9c2ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L226-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L226-L279

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical

theorem P2M_Formalism_L2_Col_mtilde_finrank_pos__fb9a55f9c2ae (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : W.Ok)
    (hpar : ∀ a : Fin (R.N R.m - 1), R.r ≤ a.val → Even (∑ τ, (W.sgTrue τ).w (posX R a))) (hg : ∀ i, 2 * X.f + 1 < Pr.g i)
    (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K)) (P : LevFam X.E X.K R.r Pr.vGs) (hP : ∀ w, (P w).H ≤ HU _ R.r) :
    0 < finrank X.K (MtildeV W Ch sel mu P) := by sorry

alias «Formalism».«L2».«Col».«mtilde_finrank_pos'» := P2M_Formalism_L2_Col_mtilde_finrank_pos__fb9a55f9c2ae
