-- Prove2me | Theorems.hex_23.hex_6a.Thm_UpperTheory_generic_cover_point_model
-- name    : UpperTheory.generic_cover_point_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:14:33.251489+00:00
-- url     : https://prove2.me/theorems/236a5bd2-5d4a-557a-a029-686cc7d8ca57
-- title:
--   Upper Theory: generic cover point model
-- statement:
--   The Upper Theory construction uses the generic cover point model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GenericCoverPointModel.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GenericCoverPointModel.lean#L15-L56

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_54.hex_50.Def_Development_AutomorphicArithmetic_DivisorFrames_TestPointLiftsToCover
import Definitions.hex_79.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralPAdicPointLabels
import Definitions.hex_08.hex_c8.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericCoverPointModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.RootFrame

theorem UpperTheory.generic_cover_point_model :
    GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) [IsLocallyNoetherian Z.X], Z.X.IsSeparated → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (ρ' : V.X ⟶ Z.X) (π : Y.X ⟶ gen Z), V.j ≫ ρ' = V.π ≫ π ≫ genι Z → ∀ (W : Y.X.Opens), (∀ y ∈ W, π y ∈ Set.range Z.jQ) → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 2 ≤ n → LabFam Z ρ' p n → ∃ K : Charts Dw Z.t V ρ' V.X, (∀ x, x ∈ K.U x) ∧ K.HTAt (π ≫ genι Z) W p n := by sorry
