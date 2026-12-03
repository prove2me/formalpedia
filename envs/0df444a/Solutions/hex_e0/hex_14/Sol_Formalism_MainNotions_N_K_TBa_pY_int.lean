-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.pY_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:48:43.475951+00:00
-- url     : https://prove2.me/submissions/94dd5e61-9595-4042-855e-25bebb46529f

import Definitions.hex_8a.hex_fc.Def_Formalism_AdmissibleDesigns_YtTarget
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
import Theorems.hex_cf.hex_5d.Thm_Formalism_MainNotions_N_K_TBa_pY_mk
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  {e : FractionRing O ≃+* LL} {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {Γ G : Type} [Group Γ] [Group G] (ι : G →* Γ)
  {N : Type} [AddCommGroup N] [Module O N]
include heO
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (v : TrV e (MK (O := O) (N × O))) (hv : ∃ m : N × O, trY e (mkK (O := O) m) = v) :
    pY e N v ∈ Set.range (algebraMap Ow LL) := by
  obtain ⟨m, rfl⟩ := hv
  rw [pY_mk, ← heO]
  exact ⟨_, rfl⟩
end Formalism.MainNotions.N.K.TBa
