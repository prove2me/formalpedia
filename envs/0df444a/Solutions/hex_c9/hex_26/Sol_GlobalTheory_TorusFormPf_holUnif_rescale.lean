-- Prove2me | solution 1 for GlobalTheory.TorusFormPf.holUnif_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:19:27.368785+00:00
-- url     : https://prove2.me/submissions/4256bba6-5794-4c0d-8232-0360d4fc20be

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealEmbeddingOrderingStatement
import Definitions.hex_84.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealEmbeddingsLinearlyIndependentStatement
import Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMultStatement
import Definitions.hex_11.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPairingOnLatticeStatement
import Definitions.hex_85.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaledUniformizationStatement
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFormStatementHolds
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_a2.hex_62.Thm_GlobalTheory_T_rescaled_uniformization
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusFormPf
namespace GlobalTheory.TorusFormPf
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (Lb : LB A.left) (g : ℕ) (u : HolUnif A Lb g) (lam : Fin g → ℂ),
    (∀ j, lam j ≠ 0) → ∃ u' : HolUnif A Lb g, (∀ w, u'.ex w = u.ex (fun j ↦ lam j * w j)) ∧
      (∀ (d : Fin g → ℝ) χ, u.IsAH (Matrix.diagonal fun j ↦ (d j : ℂ)) χ →
        ∃ χ', u'.IsAH (Matrix.diagonal fun j ↦ ((d j * ‖lam j‖ ^ 2 : ℝ) : ℂ)) χ') ∧
      (∀ W v, u'.IsDiff W v ↔ u.IsDiff (fun j ↦ lam j * W j) v) := GlobalTheory.T.rescaled_uniformization
end GlobalTheory.TorusFormPf
