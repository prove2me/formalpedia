-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.clsVReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:30.535986+00:00
-- url     : https://prove2.me/submissions/9db2d32c-d057-4f16-bb4d-1f8601ecc8b6

import Definitions.hex_ba.hex_d1.Def_Formalism_WachLatticeTwists_RealClassMaps_StatClassMapReal
import Definitions.hex_c3.hex_0d.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_ClsRowVOfMem
import Theorems.hex_ae.hex_09.Thm_Formalism_RepresentationBoundsCohomology_FIN_clsRow_of_mem
import Theorems.hex_91.hex_41.Thm_Formalism_RepresentationBoundsCohomology_FIN_clsRowV_of_mem
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn IsFGTop cupFG toH1Cocycles traceH1 transportCocycles)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
namespace Formalism.RepresentationBoundsCohomology.FIN
theorem _root_.solution : StatClsVReal := by
  intro O _ _ _ _ _ _ _ VT VT' _ _ _ _ _ _ _ _ _ _ G _ _ D T₂ V₂ _ _ _ _ ρV iV v w hw hwe a ha
  have ha' : (fun g => v (a g)) ∈ Z1 D.ρTl' := ha
  have h : (fun g => w (iV (a g))) ∈ Z1 D.ρT' := by
    refine ⟨?_, fun g k => ?_⟩
    · simp only [hw]
      exact continuous_subtype_val.comp ha'.1
    · simp only [hw]
      have := congrArg Subtype.val (ha'.2 g k)
      exact this
  rw [clsRow_of_mem D v _ ha, clsRowV_of_mem D w _ h]
  refine ⟨?_, fun h0 => ?_⟩
  · exact congrArg _ (Subtype.ext (funext fun g => (hw (a g)).symm))
  · rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 h0
    refine ⟨w.symm m, funext fun g => ?_⟩
    have h1 : w (iV (a g)) = D.ρT' g m - m := hm g
    apply w.injective
    change w (ρV g (w.symm m) - w.symm m) = _
    rw [map_sub, hwe, LinearEquiv.apply_symm_apply, h1]
end Formalism.RepresentationBoundsCohomology.FIN
