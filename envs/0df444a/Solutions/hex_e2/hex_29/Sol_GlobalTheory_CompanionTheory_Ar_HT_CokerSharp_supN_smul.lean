-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.CokerSharp.supN_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:36:46.200829+00:00
-- url     : https://prove2.me/submissions/e0d7a485-496a-4d09-bf0f-f1efc3769633

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDiv
open GlobalTheory.GroupLikeDerivation (extProd extProd_tmul inlHom inrHom mulHom extendHom inlHom_mul_inrHom
  exists_isGroupLikeElem)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
theorem _root_.solution (c : C) (f : WithConv (M →ₗ[O] C)) : supN (c • f) = ‖c‖ * supN f := by
  rw [supN, supN, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  ext m
  rw [← norm_mul]
  rfl
end GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
