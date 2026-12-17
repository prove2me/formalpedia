-- Prove2me | solution 1 for GlobalTheory.UPoinc.Transport.isSeparated_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:57.100706+00:00
-- url     : https://prove2.me/submissions/e9d4bb8c-d50e-4dbf-a157-28c30400ce92

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonBaseChangePolarizedAbelianSchemeOfGe
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_6f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrValuesUnitary
import Definitions.hex_26.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelBaseChangeCompleteDvrExtension
import Definitions.hex_37.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelTransportDeeperSetup
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.Transport
namespace GlobalTheory.UPoinc.Transport
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Geo.Tor.Level H} (Xo : Moduli Dw l) : Xo.univ.t.G.left.IsSeparated := by
  have := Xo.univ.t.semi.separated
  have : IsSeparated Xo.s := by
    obtain ⟨N, i, hi, -, e⟩ := Xo.qproj
    have : IsSeparated (PSpace.str (KA l) N) := by
      unfold PSpace.str
      infer_instance
    rw [← e]
    infer_instance
  refine ⟨?_⟩
  rw [← terminal.comp_from (Xo.univ.t.G.hom ≫ Xo.s)]
  infer_instance
end GlobalTheory.UPoinc.Transport
