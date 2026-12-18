-- Prove2me | Theorems.hex_2e.hex_a9.Thm_GlobalTheory_ChainParts_LatPart_eA_idem
-- name    : GlobalTheory.ChainParts.LatPart.eA_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:46:14.951005+00:00
-- url     : https://prove2.me/theorems/2ea95622-fc43-5afd-8d1c-77efa00477ff
-- title:
--   Lat Part: e A idem
-- statement:
--   The Lat Part construction uses the e A idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelBasisEmbeddingDecomp.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelBasisEmbeddingDecomp.lean#L38-L47

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelBasisEmbeddingDecomp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.LatPart
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]

theorem GlobalTheory.ChainParts.LatPart.eA_idem (M : AM B Λ) {r m : ℕ} (hM : GlobalTheory.VB.IsVB M.V r) {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (b : Fin n → Λ)
    {U : B.X.Opens} (hU : (U : Set B.X).Nonempty) {s : Fin m → Γ(M.V, U)} (hs : GlobalTheory.VB.IsFrame s)
    (h : ∀ i, (eA M c b).app U (s i) = s i ∨ (eA M c b).app U (s i) = 0) :
    eA M c b ≫ (𝟙 M.V - eA M c b) = 0 := by sorry
