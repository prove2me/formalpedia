-- Prove2me | Theorems.hex_40.hex_5e.Thm_GlobalTheory_ChainDesc_KerJ_mem_kerJ_iff
-- name    : GlobalTheory.ChainDesc.KerJ.mem_kerJ_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:40:01.453557+00:00
-- url     : https://prove2.me/theorems/405e7e35-e66c-51a6-a7b6-9295a6d0f4b8
-- title:
--   Ker J: mem ker J iff
-- statement:
--   The Ker J construction uses the mem ker J iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverUnique.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverUnique.lean#L52-L63

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_e8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPullbackEqZeroIff
import Definitions.hex_05.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRelationLatticeNonzerodivisorStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_e7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUnique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.KerJ

theorem GlobalTheory.ChainDesc.KerJ.mem_kerJ_iff {A R : Type} [CommRing A] [CommRing R] {p h o : ℕ} {π : A} {γ : ℕ → A} {Lie Om : Type}
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] (C : RChain p A h o π γ Lie Om) (φ : A →+* R) {r : ℕ}
    (y : Fin r → Lie) (x : Fin r → C.L 0) (hx : ∀ l, C.j (y l) = Submodule.Quotient.mk (x l)) (c : Fin r → R) :
    c ∈ C.kerJ φ y ↔ ∑ l, c l • piMap φ _ (x l).1 ∈ baseOf (φ π) h := by sorry
