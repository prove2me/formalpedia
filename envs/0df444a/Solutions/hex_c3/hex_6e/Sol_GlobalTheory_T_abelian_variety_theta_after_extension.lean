-- Prove2me | solution 1 for GlobalTheory.T.abelian_variety_theta_after_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:08.89216+00:00
-- url     : https://prove2.me/submissions/fccd35bb-5eec-4744-91f9-8b4fbc46001a

import Mathlib
import Definitions.hex_d6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyThetaAfterExtension
import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_da.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyThetaAfterExtensionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5d.hex_f6.Thm_GlobalTheory_ThetaFinite_exists_finite_hasTheta
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (P : PPAS (Sp K)), ∃ (F : Type) (_ : Field F) (_ : Algebra K F), FiniteDimensional K F ∧ ∃ (Q : PPAS (Sp F)) (ψ : Q.A.left ⟶ P.A.left), Q.IsPull P (Spec.map (CommRingCat.ofHom (algebraMap K F))) ψ ∧ Q.HasTheta := by
  first | exact @GlobalTheory.ThetaFinite.exists_finite_hasTheta | exact GlobalTheory.ThetaFinite.exists_finite_hasTheta | (intros; apply GlobalTheory.ThetaFinite.exists_finite_hasTheta <;> assumption)
end _root_.GlobalTheory.T
