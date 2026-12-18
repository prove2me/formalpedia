-- Prove2me | Theorems.hex_0e.hex_95.Thm_GlobalTheory_T_idempotent_decomposition_dual_basis
-- name    : GlobalTheory.T.idempotent_decomposition_dual_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:56:27.574808+00:00
-- url     : https://prove2.me/theorems/0e95e21a-25ce-5d31-9974-1ca6c154adeb
-- title:
--   T: idempotent decomposition dual basis
-- statement:
--   The T construction uses the idempotent decomposition dual basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentDecompositionDualBasisStatement.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentDecompositionDualBasisStatement.lean#L20-L22

import Mathlib
import Definitions.hex_a9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentDecompositionDualBasis
import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentDecompositionDualBasisStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idempotent_decomposition_dual_basis : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ] {R : Type} [CommRing R] [Algebra R Γ(B.X, ⊤)] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) (ev : ι → (Λ →+* R)) (cf : ι → Fin n → R) (hev : ∀ τ σ, ∑ k, cf τ k * ev σ (b k) = if σ = τ then 1 else 0) (hn : Fintype.card ι = n) (τ : ι) (M : AM B Λ) (hM : IsAdd M), eA M (fun k => algebraMap R Γ(B.X, ⊤) (cf τ k)) b ≫ eA M (fun k => algebraMap R Γ(B.X, ⊤) (cf τ k)) b =
      eA M (fun k => algebraMap R Γ(B.X, ⊤) (cf τ k)) b := by sorry
