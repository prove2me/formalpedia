-- Prove2me | solution 2 for Formalism.L2.Col.mtVal_dualP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:00:56.086486+00:00
-- url     : https://prove2.me/submissions/7a6ce1c7-4433-4ef4-88c7-5baca1bf6cd3

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_37.hex_5c.Thm_Formalism_L2_Col_roundPk_dualP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (j : ℕ) (SG : Finset (HeightOneSpectrum (𝓞 X.E))) : (mtVal W j SG).DualP :=
  roundPk_dualP _ _ hX (fun d => d.2.lat) fun d => d.2.uni
end Formalism.L2.Col
