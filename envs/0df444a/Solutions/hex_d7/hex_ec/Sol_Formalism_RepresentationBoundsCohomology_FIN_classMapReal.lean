-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.classMapReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:24:21.238512+00:00
-- url     : https://prove2.me/submissions/17ac874d-ceef-4f56-a229-9e6c15cc1fa3

import Definitions.hex_ba.hex_d1.Def_Formalism_WachLatticeTwists_RealClassMaps_StatClassMapReal
import Definitions.hex_c3.hex_0d.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_ClsRowVOfMem
import Theorems.hex_ae.hex_09.Thm_Formalism_RepresentationBoundsCohomology_FIN_clsRow_of_mem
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
theorem _root_.solution : StatClassMapReal := by
  intro O _ _ _ _ _ _ _ VT VT' _ _ _ _ _ _ _ _ _ _ G _ _ D T₂ _ _ ρ₂ v hv Fs
  refine ⟨fun a ha b hb => ?_, fun c a ha => ?_, fun a ha => ?_, fun x _ => ?_⟩
  · have hab : a + b ∈ zcRow D v := add_mem ha hb
    rw [clsRow_of_mem D v _ hab, clsRow_of_mem D v _ ha, clsRow_of_mem D v _ hb, ← Submodule.Quotient.mk_add]
    exact congrArg _ (Subtype.ext (funext fun g => map_add v _ _))
  · have hca : c • a ∈ zcRow D v := Submodule.smul_mem _ c ha
    rw [clsRow_of_mem D v _ hca, clsRow_of_mem D v _ ha, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (funext fun g => map_smul v _ _))
  · rw [clsRow_of_mem D v _ ha, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 h
      refine ⟨v.symm m, funext fun g => ?_⟩
      have h1 : v (a g) = D.ρTl' g m - m := hm g
      apply v.injective
      change v (ρ₂ g (v.symm m) - v.symm m) = v (a g)
      rw [map_sub, hv, LinearEquiv.apply_symm_apply, h1]
    · rintro ⟨m, hm⟩
      refine (mem_coboundaries1 _ _).2 ⟨v m, fun g => ?_⟩
      change v (a g) = _
      rw [← hm]
      change v (ρ₂ g m - m) = _
      rw [map_sub, hv]
  · induction x using Submodule.Quotient.induction_on with
    | _ c =>
      have h : (fun g => v (v.symm (c.1 g))) ∈ Z1 D.ρTl' := by
        simpa using c.2
      refine ⟨fun g => v.symm (c.1 g), h, ?_⟩
      rw [clsRow_of_mem D v _ h]
      exact congrArg _ (Subtype.ext (funext fun g => (v.apply_symm_apply _).symm))
end Formalism.RepresentationBoundsCohomology.FIN
