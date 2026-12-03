-- Prove2me | solution 1 for Formalism.MainNotions.N.K.invariants_length_sup_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:38:57.017148+00:00
-- url     : https://prove2.me/submissions/4d0349dc-9b99-42c2-b25e-ea7d24e0fae0

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound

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
theorem _root_.solution (hF : FiniteCharacterInvariants i dc) : invariantsLengthSup i dc ≠ ⊤ := by
  rw [← lt_top_iff_ne_top]
  unfold invariantsLengthSup
  rw [Finset.sup_lt_iff (bot_lt_top : (⊥ : ℕ∞) < ⊤)]
  rintro ⟨w, k⟩ hp
  rw [Finset.mem_product] at hp
  exact hF w hp.1 k hp.2
end Formalism.MainNotions.N.K
