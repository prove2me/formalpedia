-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.shapeRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:48:45.637397+00:00
-- url     : https://prove2.me/submissions/f4d25a20-1486-4d31-a70c-7a0252fe4302

import Definitions.hex_ab.hex_98.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Statement
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_6b.hex_01.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_LocallyConstantH1Eq
import Theorems.hex_32.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_LocallyConstantCohomology_locallyConstantH1_eq
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_2d.hex_90.Thm_ReciprocityTheory_ChartRestriction_T2_quotShape_G
import Theorems.hex_79.hex_3b.Thm_ReciprocityTheory_ChartRestriction_T2_quotShape_G_unr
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
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
namespace Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
theorem _root_.solution : StatShapeRow := by
  intro p _ K O _ _ _ _ _ _ _ A T' G _ _ _ _ _ M _ _ _ _ r χ Dw _ ε e hK hO hF i hε ⟨u⟩ hact
  constructor
  · intro he
    rw [locallyConstantH1_eq]
    exact ReciprocityTheory.ChartRestriction.T2.quotShape_G hK hO hF i (ε := ε.comp Dw.subtype) hε e he u _
      (fun g m => hact g.1 g.2 m)
  · intro he I hI
    subst he
    rw [locallyConstantH1_eq]
    exact ReciprocityTheory.ChartRestriction.T2.quotShape_G_unr hK hO hF i u _
      (fun g m => by
        have := hact g.1 g.2 m
        simp only [pow_zero, inv_one, Units.val_one, one_smul] at this
        exact this) I hI
end Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
