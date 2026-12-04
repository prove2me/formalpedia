-- Prove2me | solution 1 for GlobalTheory.FlagPull.isQuasicoherent_and_hasFlag_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:53.369243+00:00
-- url     : https://prove2.me/submissions/44fdc706-27c4-4b87-99d1-991245a2a7a5

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Theorems.hex_78.hex_0d.Thm_P2M_GlobalTheory_FlagPull_isQuasicoherent_X__308ac95cf6b8
import Theorems.hex_6c.hex_97.Thm_GlobalTheory_FlagPull_mono_pullback_map_f
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_aa.hex_7e.Thm_GlobalTheory_QCoh_exact_map_pullback
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.FlagPull
namespace GlobalTheory.FlagPull
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) {E : X.Modules}
    {l : List (LB X)} (h : HasFlag E l) :
    E.IsQuasicoherent ∧ HasFlag ((Scheme.Modules.pullback f).obj E) (l.map fun L => L.pull f) := by
  induction h with
  | nil h => exact ⟨QCoh.isQuasicoherent_of_isZero h, .nil (Functor.map_isZero _ h)⟩
  | @cons L l S hS hL e h ih =>
    obtain ⟨h₁, ih⟩ := ih
    have h₃ : IsVB S.X₃ 1 := (isVB_toMod hL).of_iso e.symm
    haveI := h₁
    haveI h₂ : S.X₂.IsQuasicoherent := isQuasicoherent_X₂ S hS h₃
    refine ⟨h₂, ?_⟩
    have := hS.epi_g
    obtain ⟨φ⟩ := nonempty_pullback_toMod_iso hL f
    have hS' : (S.map (Scheme.Modules.pullback f)).ShortExact :=
      ShortComplex.ShortExact.mk' (QCoh.exact_map_pullback f hS.exact).1
        (mono_pullback_map_f f S hS h₃) (QCoh.exact_map_pullback f hS.exact).2
    exact .cons (S.map (Scheme.Modules.pullback f)) hS' (Semi.LB.isLB_pull hL f)
      ((Scheme.Modules.pullback f).mapIso e ≪≫ φ) ih
end GlobalTheory.FlagPull
