-- Prove2me | Theorems.hex_3d.hex_4a.Thm_GlobalTheory_SerSys_TameGen_exists_simple
-- name    : GlobalTheory.SerSys.TameGen.exists_simple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:44:58.021727+00:00
-- url     : https://prove2.me/theorems/3d4a8431-f519-56d0-8357-98807e8385c0
-- title:
--   Tame Gen: exists simple
-- statement:
--   The Tame Gen construction uses the exists simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrincipalCongruenceFixedVectorsLeSmoothVectors.lean#L53-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrincipalCongruenceFixedVectorsLeSmoothVectors.lean#L53-L101

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_5c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChainStatement
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.TameGen
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp CategoryTheory
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.SerSys.TameGen.exists_simple {G W : Type} [Group G] [Fintype G] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W)
    (e : MonoidAlgebra ℂ G) (he : ∀ a, e * a = a * e) (w : W) (hw : w ≠ 0) (hew : σ.asAlgebraHom e w = w) :
    ∃ (τ : FDRep ℂ G) (φ : τ →ₗ[ℂ] W), Simple τ ∧ Function.Injective φ ∧ (∀ x u, φ (τ.ρ x u) = σ x (φ u)) ∧
      Representation.asAlgebraHom τ.ρ e = 1 := by sorry
