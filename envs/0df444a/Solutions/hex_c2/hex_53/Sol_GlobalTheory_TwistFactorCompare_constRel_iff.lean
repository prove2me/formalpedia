-- Prove2me | solution 1 for GlobalTheory.TwistFactorCompare.constRel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:22:09.600418+00:00
-- url     : https://prove2.me/submissions/6aba5558-5b2f-4164-81e5-eb54deae5850

import Mathlib
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Theorems.hex_d8.hex_5b.Thm_GlobalTheory_TwistFactorCompare_root_mul_inv
import Theorems.hex_13.hex_7c.Thm_GlobalTheory_TwistFactorCompare_constTwist_iff
import Theorems.hex_ee.hex_91.Thm_GlobalTheory_TwistFactorCompare_base_eq_one
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory GlobalTheory.TwistFactorCompare
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
variable {R i}
namespace GlobalTheory.TwistFactorCompare
theorem _root_.solution (hv : R.thP_vP) (cx : T0 → GA D (Wc D i) → ℂ) :
    ConstRel R i cx ↔ FrameRel R i cx ∧ BaseIn (D := D) (cx A.μ0) := by
  have one : ∃ m : ℕ, 0 < m ∧ (1 : D.what₂.LL) ^ m = 1 := ⟨1, one_pos, one_pow _⟩
  constructor
  · intro H
    obtain ⟨z, hz, Hz⟩ := H A.μ0
    have hz0 : D.what₂.embLL z ≠ 0 := (map_ne_zero _).2 (root_mul_inv one hz).1
    have hb : ∀ h, cx A.μ0 h = (D.what₂.embLL z)⁻¹ := fun h => eq_inv_of_mul_eq_one_right (base_eq_one hv Hz h)
    refine ⟨fun t => ?_, 1 * z⁻¹, (root_mul_inv one hz).2, fun h => by rw [hb, one_mul, map_inv₀]⟩
    obtain ⟨ζ, hζ, Hζ⟩ := H t
    refine ⟨ζ * z⁻¹, (root_mul_inv hζ hz).2, fun h => ?_⟩
    rw [(constTwist_iff hv _ _ _).1 Hζ h, smul_smul, hb, map_mul, map_inv₀]
    congr 1
    ring
  · rintro ⟨H, z, hz, hb⟩ t
    obtain ⟨ζ, hζ, Hζ⟩ := H t
    have hz0 : D.what₂.embLL z ≠ 0 := (map_ne_zero _).2 (root_mul_inv one hz).1
    refine ⟨ζ * z⁻¹, (root_mul_inv hζ hz).2, (constTwist_iff hv _ _ _).2 fun h => ?_⟩
    rw [← inv_smul_smul₀ hz0 (FrameConstantVectors.frameVec (R.ωP i t) (R.vacP i) h), ← hb h, Hζ h, smul_smul, hb, map_mul, map_inv₀]
    congr 1
    ring
end GlobalTheory.TwistFactorCompare
