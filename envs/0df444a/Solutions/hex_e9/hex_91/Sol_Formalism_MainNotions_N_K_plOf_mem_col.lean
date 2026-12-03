-- Prove2me | solution 1 for Formalism.MainNotions.N.K.plOf_mem_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:43:09.220769+00:00
-- url     : https://prove2.me/submissions/c2f22334-c44e-4b2c-a01c-ccac23289c70

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_fa.hex_e3.Thm_Formalism_MainNotions_N_K_col_mem_plSet
import Theorems.hex_78.hex_9d.Thm_Formalism_MainNotions_N_K_plOf_idx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.K
theorem _root_.solution {n : ℕ} (hn : n ∈ colsN i dc) : plOf i dc n ∈ dc.col := by
  unfold colsN at hn
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hn
  rw [plOf_idx i dc (col_mem_plSet i dc hv)]
  exact hv
end Formalism.MainNotions.N.K
