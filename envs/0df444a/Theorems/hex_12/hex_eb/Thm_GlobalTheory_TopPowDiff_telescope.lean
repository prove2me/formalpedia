-- Prove2me | Theorems.hex_12.hex_eb.Thm_GlobalTheory_TopPowDiff_telescope
-- name    : GlobalTheory.TopPowDiff.telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:55:24.643749+00:00
-- url     : https://prove2.me/theorems/12eb49c3-3dd5-5a23-9ba1-7ca432cffdda
-- title:
--   Top Pow Diff: telescope
-- statement:
--   The Top Pow Diff construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBound.lean#L149-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBound.lean#L149-L191

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBound
import Theorems.hex_23.hex_b9.Thm_Formalism_DivisionValues_W8_telescope
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_TranslMove_telescope

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopPowDiff
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem GlobalTheory.TopPowDiff.telescope {D : ℕ} (num : GlobalTheory.VertForm.Form E D) (hs : GlobalTheory.VertForm.IsSymm num) (x y : E) :
    num (fun _ => x) - num (fun _ => y) =
      ∑ i : Fin (D + 1), num (Fin.cons (x - y) fun j : Fin D => if (j : ℕ) < i then x else y) := by sorry
