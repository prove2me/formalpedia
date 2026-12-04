-- Prove2me | solution 1 for Formalism.L2.Col.mtilde_cl_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:38:26.693711+00:00
-- url     : https://prove2.me/submissions/40d74dd6-48ce-4e94-9ffa-008cd240dcc1

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_ed.hex_1d.Thm_P2M_Formalism_L2_Col_X__pos_7a6ec97530f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (P : LevFam X.E X.K R.r Pr.vGs) : Nonempty (mtildeGSD W Ch sel mu P).Cl :=
  have : NeZero (R.N R.m - 1) := ⟨(X'_pos R).ne'⟩
  ⟨(mtildeGSD W Ch sel mu P).cls (DecoSet.base X.E (R.N R.m - 1) ∅ (rowSG Pr sel mu))⟩
end Formalism.L2.Col
