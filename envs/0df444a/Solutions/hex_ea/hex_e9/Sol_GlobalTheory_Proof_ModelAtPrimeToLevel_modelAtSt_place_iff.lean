-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.modelAtSt_place_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:23:55.612742+00:00
-- url     : https://prove2.me/submissions/958e8190-1549-4f2d-81c4-1d116d0d1c92

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_uniform_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution (Xo : Moduli Dw l) (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F)) :
    ModelAtSt Xo c la ↔
      ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e → HasModelPush Xo c T io := by
  refine Iff.trans ?_ (uniform_iff Xo c la fun _ _ _ Y => Y.N3 ∧ PushInvertible Y.t.G Y.t.PP.L)
  constructor
  · rintro ⟨O, i, β, Y, h3, hP, hb⟩
    exact ⟨O, i, β, Y, ⟨h3, hP⟩, hb⟩
  · rintro ⟨O, i, β, Y, ⟨h3, hP⟩, hb⟩
    exact ⟨O, i, β, Y, h3, hP, hb⟩
end GlobalTheory.Proof.ModelAtPrimeToLevel
