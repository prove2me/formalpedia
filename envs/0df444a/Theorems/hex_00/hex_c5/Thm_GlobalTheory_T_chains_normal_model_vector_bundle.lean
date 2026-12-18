-- Prove2me | Theorems.hex_00.hex_c5.Thm_GlobalTheory_T_chains_normal_model_vector_bundle
-- name    : GlobalTheory.T.chains_normal_model_vector_bundle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:27:02.638517+00:00
-- url     : https://prove2.me/theorems/00c57733-53f0-545e-ab7a-fef1a11d8822
-- title:
--   T: chains normal model vector bundle
-- statement:
--   The T construction uses the chains normal model vector bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsNormalModelVectorBundleStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsNormalModelVectorBundleStatement.lean#L15-L16

import Mathlib
import Definitions.hex_25.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundle
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_d7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chains_normal_model_vector_bundle : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] [Module.Finite ℤ Λ] (h o r r' : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (C : ChainsBp p h o Lie Om π γ), GlobalTheory.IsNormalScheme B.X → IsAdd Lie → IsAdd Om → GlobalTheory.VB.IsVB Lie.V r → GlobalTheory.VB.IsVB Om.V r' → IsRootOfP p π (p - 1) → (∀ k ≤ o, IsRootOfP p (γ k) (p ^ (k + 1))) → IsSys C M → ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (P : PreChain p o ((pullA f.f).obj Lie) ((pullA f.f).obj Om) (f.f.appTop π)), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ KerMatch C f.f P.j.hom P.ρ.hom := by sorry
