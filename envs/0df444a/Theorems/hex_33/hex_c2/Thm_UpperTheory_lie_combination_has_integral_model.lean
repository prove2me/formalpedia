-- Prove2me | Theorems.hex_33.hex_c2.Thm_UpperTheory_lie_combination_has_integral_model
-- name    : UpperTheory.lie_combination_has_integral_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:29.186954+00:00
-- url     : https://prove2.me/theorems/33c2260e-433f-5306-b169-31c14e943474
-- title:
--   Upper Theory: lie combination has integral model
-- statement:
--   The Upper Theory construction uses the lie combination has integral model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieCombinationHasIntegralModel.lean#L253-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieCombinationHasIntegralModel.lean#L253-L309

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_ee.hex_40.Def_Development_AutomorphicArithmetic_DivisorFrames_LieCombinationHasIntegralModel
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare

theorem UpperTheory.lie_combination_has_integral_model :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (K : Type) [Field K] [NumberField K] (F : GlobalTheory.LieHt.SemiFib K) (t : SAB H (Sp K)) (e : F.P₀.A ≅ t.G), IsMonHom e.hom → ∀ (m : ℕ) (u : Fin m → Fin F.P₀.g → K) (w : Fin m → (epsR K ⟶ F.P₀.A)), LinearIndependent K u → (∀ i, IsLieComb (u i) F.v (w i)) → ∀ (𝔓 : HeightOneSpectrum (𝓞 K)), HasModel t 𝔓 ∧ ∀ (b : Fin m → Fin F.P₀.g → K) (M : Matrix (Fin m) (Fin m) K), GlobalTheory.PtDeg.LocBasis 𝔓 (F.lieLat ⊓ (Submodule.span K (Set.range u)).restrictScalars (𝓞 K)) b → (∀ i, u i = ∑ j, M i j • b j) → EigenvectorLieDegree.IsLocOrd t.G (fun i => w i ≫ e.hom) 𝔓 (vAdd 𝔓 M.det : ℝ) := by sorry
