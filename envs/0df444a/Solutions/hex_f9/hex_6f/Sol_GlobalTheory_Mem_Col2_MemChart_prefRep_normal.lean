-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.prefRep_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:09.530163+00:00
-- url     : https://prove2.me/submissions/d0b2a28f-93c6-4c17-9fd9-8d6a7a5f8df2

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution {G D A : Type} [Group G] [MulAction G D] [Nonempty A] (f : D → A) (pref : D → Prop)
    (hp : ∀ q, pref q ↔ f q = Classical.epsilon fun r => ∃ g : G, r = f (g • q)) (q : D) :
    f (prefRep (G := G) pref (Quotient.mk _ q)) = Classical.epsilon fun r => ∃ g : G, r = f (g • q) := by
  have key : ∀ p, Quotient.mk (MulAction.orbitRel G D) p = Quotient.mk _ q →
      (fun r => ∃ g : G, r = f (g • p)) = fun r => ∃ g : G, r = f (g • q) := fun p h => by
    obtain ⟨a, rfl⟩ : ∃ a : G, a • q = p := MulAction.orbitRel_apply.1 (Quotient.exact h)
    funext r
    refine propext ⟨fun ⟨g, e⟩ => ⟨g * a, by rw [mul_smul]; exact e⟩, fun ⟨g, e⟩ => ⟨g * a⁻¹, ?_⟩⟩
    rw [mul_smul, inv_smul_smul]
    exact e
  have hex : ∃ p, Quotient.mk (MulAction.orbitRel G D) p = Quotient.mk _ q ∧ pref p := by
    obtain ⟨g, e⟩ := Classical.epsilon_spec (p := fun r => ∃ g : G, r = f (g • q)) ⟨_, 1, rfl⟩
    have h : Quotient.mk (MulAction.orbitRel G D) (g • q) = Quotient.mk _ q := Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
    exact ⟨g • q, h, (hp _).2 (by rw [key _ h]; exact e.symm)⟩
  unfold prefRep
  rw [dif_pos hex, (hp _).1 hex.choose_spec.2, key _ hex.choose_spec.1]
end GlobalTheory.Mem.Col2.MemChart
