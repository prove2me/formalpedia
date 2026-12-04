-- Prove2me | solution 1 for GlobalTheory.StringDecomp.iso_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:32.868567+00:00
-- url     : https://prove2.me/submissions/6f429838-379a-4156-8690-b7165ae21fcd

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.StringDecomp
theorem _root_.solution (i : N.Loc) {P : A.AV i} {Pa : List (Part A.CG)} (hBC : IsBCV N A i P Pa) (w : PlE H)
    (hw : SplitOut N i w) : A.unr (isoLoc N A Pa w) := by
  obtain ⟨hsp, hl, hS, hQ⟩ := hw
  rw [hBC.2.2.2.1 w hsp]
  refine A.locV_unr i P w hsp hQ (fun k hk => ?_) (fun hk => ?_)
  · apply hS
    rw [N.S_def]
    refine ⟨?_, hl⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
  · apply hS
    rw [N.S_def]
    exact ⟨Or.inr (Or.inr hk), hl⟩
end GlobalTheory.StringDecomp
