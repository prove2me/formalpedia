-- Prove2me | solution 1 for P2M_GlobalTheory_ChainParts_PartExact_proj___ac4544c626b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:58:26.705698+00:00
-- url     : https://prove2.me/submissions/6781d277-41e1-4c10-b3f0-8642714d3161

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExact
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_1e.hex_0b.Thm_P2M_GlobalTheory_HodgeTateImage_lift___a6b2a1cebbed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.PartExact
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ)
namespace GlobalTheory.ChainParts.PartExact
theorem _root_.solution (M : AM B Λ) (h : eA M c a ≫ eA M c a = eA M c a) : proj c a M h ≫ partι c a M = eA M c a :=
  kernel.lift_ι _ _ _
end GlobalTheory.ChainParts.PartExact
