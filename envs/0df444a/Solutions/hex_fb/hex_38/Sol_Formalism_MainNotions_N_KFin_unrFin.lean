-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.unrFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:04.426937+00:00
-- url     : https://prove2.me/submissions/264362fa-b8c9-48d4-bdce-49fa6706de0d

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Theorems.hex_69.hex_23.Thm_Formalism_MainNotions_N_KFin_uCol_spec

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
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.RepresentationBoundsCohomology.FIN ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (hU : ∀ l, UnrHom i dc l) (hF : ∀ l, UnrFinIn i dc δO l) : KHf.UnrFin i dc δO (uz i dc δO) := by
  intro l
  exact hF l (uCol i dc l) (uCol_spec i dc l (hU l)).1
end Formalism.MainNotions.N.KFin
