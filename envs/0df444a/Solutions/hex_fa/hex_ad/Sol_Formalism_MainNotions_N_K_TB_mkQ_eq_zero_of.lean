-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TB.mkQ_eq_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:44:23.110314+00:00
-- url     : https://prove2.me/submissions/4509c095-6760-4e24-91e3-cf6fd252af96

import Definitions.hex_a9.hex_e4.Def_Formalism_AdmissibleDesigns_TrCMemZ1D
import Definitions.hex_2d.hex_db.Def_Formalism_AdmissibleDesigns_MemUnramifiedOfCoboundary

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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
variable {O Γ M : Type} [CommRing O] [Group Γ] [AddCommGroup M] [Module O M] (ρ : Representation O Γ M)
namespace Formalism.MainNotions.N.K.TB
theorem _root_.solution (z : coZ1s ρ) (h : (z : Γ → M) ∈ coB1 ρ) :
    (Submodule.mkQ _ z : H1z ρ) = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).mpr h
end Formalism.MainNotions.N.K.TB
