-- Prove2me | solution 1 for GlobalTheory.TorsionFormCompare.isSmulPt_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:31:41.480611+00:00
-- url     : https://prove2.me/submissions/83ff10cb-a4d5-4af3-8168-806e4631b2e4

import Mathlib
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartOfIsFinitePart
import Theorems.hex_e2.hex_2b.Thm_GlobalTheory_GeneratorLaw_pt_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.TorsionFormCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.KernelNoTorsion IsLocalRing
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {Gt : Over (Sp R)} [GrpObj Gt]
  {Φ : ∀ T, (T ⟶ Gt) ≃ GtPt D T}
namespace GlobalTheory.TorsionFormCompare
theorem _root_.solution (hG : GlobalFnsSt) {O : Type} [CommRing O] [StarRing O] [Module O D.X] {oa : D.OAct O} {a : O}
    {T : Over (Sp R)} {g g' g'' : GtPt D T} (h : IsSmulPt oa a g g') (h' : IsSmulPt oa a g g'') : g' = g'' := by
  obtain ⟨b, v⟩ := (isSmulPt_iff hG oa _ _ _).1 h
  obtain ⟨b', v'⟩ := (isSmulPt_iff hG oa _ _ _).1 h'
  exact pt_ext (b.trans b'.symm) fun χ y J hJ => (v χ y J hJ).trans (v' χ y J hJ).symm
end GlobalTheory.TorsionFormCompare
