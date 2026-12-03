-- Prove2me | solution 1 for Formalism.MainNotions.N.KOrb.cycMatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:48:09.844779+00:00
-- url     : https://prove2.me/submissions/835adb09-8ac7-4f30-9e7f-6c0b8535efe2

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Theorems.hex_e4.hex_1d.Thm_Formalism_MainNotions_N_KOrb_eps_eq_chiQ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.N.KOrb
theorem _root_.solution [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
    [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)] {w : ℕ}
    {VT VT' : Type}
    [AddCommGroup VT] [Module (D.nd.O i) VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul (D.nd.O i) VT]
    [AddCommGroup VT'] [Module (D.nd.O i) VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul (D.nd.O i) VT']
    (Dat : Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) VT VT')
    (hε : ∀ g : ↥(Γn i dc w), Dat.ε g = epsU D.nd i (g : GE D.nd))
    (hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i)) :
    KBKa.CycMatch Dat (eK (D.nbr i _ hn)) (Br.iota D.nbr i _ hn) (Br.PD D.loc D.nbr i _ hn) := by
  intro g
  rw [hε]
  apply Subtype.ext
  have hχ : (((Br.PD D.loc D.nbr i _ hn).χ g : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) =
      (((D.loc (D.nd.l i)).χQ (g : Formalism.BasicNotions.Loc.GQ (D.nd.l i)) : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) :=
    (D.loc (D.nd.l i)).PD_χ _ g
  show _ = ((algebraMap ℚ_[D.nd.l i] (Br.LLw (D.nbr i _ hn))
    (((Br.PD D.loc D.nbr i _ hn).χ g : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) : Br.LLw (D.nbr i _ hn)) :
      Formalism.BasicNotions.Loc.Om (D.nd.l i))
  rw [hχ]
  exact eps_eq_chiQ i hn g
end Formalism.MainNotions.N.KOrb
