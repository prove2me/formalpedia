-- Prove2me | solution 1 for GlobalTheory.ArcQ.DatumBasis.eigBasis_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:59.848906+00:00
-- url     : https://prove2.me/submissions/86eb1ba5-77ec-4c99-84de-cd789507da10

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_7d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnityStatement
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Theorems.hex_f6.hex_53.Thm_GlobalTheory_ArcQ_DatumBasis_exists_comb
import Theorems.hex_81.hex_af.Thm_GlobalTheory_ArcQ_DatumBasis_comb_coord
import Theorems.hex_6a.hex_f7.Thm_GlobalTheory_ArcQ_DatumBasis_eig_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.DatumBasis
open MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open GlobalTheory.Serre
variable {R O : Type} [CommRing R] [CommRing O] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (a : OAct O G)
  {g : ℕ} {B : Fin g → (epsR R ⟶ G)} (hB : IsLieBasis B)
include hB
namespace GlobalTheory.ArcQ.DatumBasis
theorem _root_.solution {M : O → Matrix (Fin g) (Fin g) R} (hM : ∀ x i, IsLieComb (M x i) B (B i ≫ a.act x))
    {m : ℕ} {U : Fin m → Fin g → R} {u : Fin m → (epsR R ⟶ G)} (hU : ∀ k, IsLieComb (U k) B (u k)) (ρ : O → R) :
    (∀ w : epsR R ⟶ G, IsTangent w → (∀ x, (w ≫ a.act x).left = spMap (epsScaleR (ρ x)) ≫ w.left) →
      ∃! cf : Fin m → R, IsLieComb cf u w) ↔
    ∀ z : Fin g → R, (∀ x, z ᵥ* M x = ρ x • z) → ∃! cf : Fin m → R, z = ∑ k, cf k • U k := by
  constructor
  · intro h z hz
    obtain ⟨w, hw, hc⟩ := exists_comb a hB z
    exact (existsUnique_congr (comb_coord a hB hU hc)).1
      (h w hw fun x => (eig_coord a hB (hM x) hc _).2 (hz x))
  · intro h w hw he
    obtain ⟨z, hc, -⟩ := hB.2 w hw
    exact (existsUnique_congr (comb_coord a hB hU hc)).2
      (h z fun x => (eig_coord a hB (hM x) hc _).1 (he x))
end GlobalTheory.ArcQ.DatumBasis
