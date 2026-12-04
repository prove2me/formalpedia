-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.LateralTheory.exists_pt_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:06.912487+00:00
-- url     : https://prove2.me/submissions/9814c356-c2ea-49f9-9f37-1ab94cac4e2a

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_6c.hex_48.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProjectiveUnramifiedQuotient
import Definitions.hex_73.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HenselianQuasiFiniteFinitePartStatement
import Definitions.hex_3e.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFiniteStatement
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_ce.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqBtOrderTopStatement
import Definitions.hex_21.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrderStatement
import Definitions.hex_98.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderTranslationInvariantStatement
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_04.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFinitePartMulConstant
import Theorems.hex_cc.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_BT_LateralTheory_point_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_79.hex_10.Thm_GlobalTheory_OnePoint_point_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ee.Thm_GlobalTheory_TorsionZero_point_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.LateralTheory
variable {V : Type} [CommRing V] [IsDomain V] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.LateralTheory
theorem _root_.solution (Γ : QFGroup V T) (σ : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ Γ.G) :
    ∃ t, toUnit (genPt V) ≫ σ = Γ.pt t := by
  let c := toUnit (genPt V) ≫ σ
  let x₀ : Spec (CommRingCat.of (FractionRing V)) := default
  have hover : ∀ c' : genPt V ⟶ Γ.G, c'.left ≫ Γ.G.hom =
      Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) := fun c' => Over.w c'
  have hgen : (Γ.G.hom (c.left x₀)).asIdeal = ⊥ := by
    have e : Γ.G.hom (c.left x₀) =
        (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))) x₀ := by
      rw [← hover c]; rfl
    have hx₀ : x₀.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.isPrime.ne_top
    rw [e]
    change Ideal.comap (algebraMap V (FractionRing V)) x₀.asIdeal = ⊥
    rw [hx₀]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective V (FractionRing V))
  obtain ⟨t, x, hx⟩ := Γ.pt_onto _ hgen
  refine ⟨t, Over.OverMorphism.ext ?_⟩
  exact point_ext Γ.G.hom _ _ (hover _) (hover _) x₀ x hx.symm
end GlobalTheory.CompanionTheory.Ar.BT.LateralTheory
