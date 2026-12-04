-- Prove2me | solution 1 for GlobalTheory.ArcType.ext_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:31:31.231453+00:00
-- url     : https://prove2.me/submissions/ea0bf1da-2749-40cf-9a47-f99a7d6ecbf4

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_eb.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangentStatement
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_2a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterAnalyticVectorsIndependentBlockType
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_HolHom_le_preimage_iff
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open GlobalTheory GlobalTheory.ArcType
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries MonObj
namespace GlobalTheory.ArcType
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {p q : Sp (DualNumber R) ⟶ X}
    (h₀ : spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ p = spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ q)
    (h₁ : ∀ (V : X.Opens) (f : Γ(X, V)), ⊤ ≤ p ⁻¹ᵁ V → ⊤ ≤ q ⁻¹ᵁ V →
      TrivSqZeroExt.snd (valR p V f) = TrivSqZeroExt.snd (valR q V f)) : p = q := by
  have := ConstTan.isLocalRing_dual R
  have : IsLocalHom (TrivSqZeroExt.fstHom R R R).toRingHom :=
    ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h⟩
  have hc : spMap (TrivSqZeroExt.fstHom R R R).toRingHom (IsLocalRing.closedPoint R) =
      IsLocalRing.closedPoint (DualNumber R) := IsLocalRing.comap_closedPoint _
  have hpq : p (IsLocalRing.closedPoint (DualNumber R)) = q (IsLocalRing.closedPoint (DualNumber R)) := by
    rw [← hc]
    exact congrArg (fun r : Sp R ⟶ X => r (IsLocalRing.closedPoint R)) h₀
  obtain ⟨_, ⟨V, hV, rfl⟩, hm, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p (IsLocalRing.closedPoint (DualNumber R)))) isOpen_univ
  have hp : ⊤ ≤ p ⁻¹ᵁ V := (Points.le_preimage_iff p V).2 hm
  have hq : ⊤ ≤ q ⁻¹ᵁ V := (Points.le_preimage_iff q V).2 (hpq ▸ hm)
  refine Points.ext_of_valR hV hp hq fun f => TrivSqZeroExt.ext ?_ (h₁ V f hp hq)
  exact (Points.valR_spMap_comp _ p V hp f).symm.trans
    ((congrArg (fun r => valR r V f) h₀).trans (Points.valR_spMap_comp _ q V hq f))
end GlobalTheory.ArcType
