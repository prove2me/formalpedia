-- Prove2me | Theorems.hex_2c.hex_4d.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_isometric_pull_fs
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.isometric_pull_fs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:52.541837+00:00
-- url     : https://prove2.me/theorems/2c4d404c-3969-5062-b101-af5b54b9278d
-- title:
--   Frame Height Scaling: isometric pull fs
-- statement:
--   The Frame Height Scaling construction uses the isometric pull fs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L356-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L356-L485

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_ZH_RatModel_IsHom_inducedModelMorphism_comp_structureMap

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.isometric_pull_fs {Z M : RatModel o Ω} {π : M.Z ⟶ Z.Z} (hπ : Z.IsHom M (AlgHom.id o Ω) π) {m : ℕ}
    {t : Fin m → Ω} {H' : LB Z.Z} (hH' : H'.IsLB) {e' : H'.ι → Ω} (he' : Z.GenTriv H' e') {s' : Fin m → H'.Sec}
    (hv' : ∀ k, Z.HasVal e' (s' k) (t k)) (hs' : ⨆ k, nonzeroLocus (s' k) = ⊤)
    {H : LB M.Z} (hH : H.IsLB) {e : H.ι → Ω} (he : M.GenTriv H e) {s : Fin m → H.Sec}
    (hv : ∀ k, M.HasVal e (s k) (t k)) (hs : ⨆ k, nonzeroLocus (s k) = ⊤)
    (Mt Mt' : (o →+* ℂ) → Matrix (Fin m) (Fin m) ℂ) (hdet hc hdet' hc') (r : ℝ)
    (hM : ∀ σ, Mt' σ = ((Real.exp r : ℝ) : ℂ) • Mt σ) :
    ((HermLB.fs Z.s hH' s' hs' Mt' hdet' hc').pull π hπ.inducedModelMorphism_comp_structureMap).Isometric
      ((HermLB.fs M.s hH s hs Mt hdet hc).shift (fun _ => r) (fun _ => rfl)) := by sorry
