-- Prove2me | Theorems.hex_13.hex_ee.Thm_GlobalTheory_ChainDesc_dvd_of_map_dvd_and_mem_smul_top
-- name    : GlobalTheory.ChainDesc.dvd_of_map_dvd_and_mem_smul_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:40:59.728837+00:00
-- url     : https://prove2.me/theorems/13eedaaf-5061-538a-9ae7-f759bcf2c0ee
-- title:
--   Chain Desc: dvd of map dvd and mem smul top
-- statement:
--   The Chain Desc construction uses the dvd of map dvd and mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityBaseChangeProjective.lean#L51-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityBaseChangeProjective.lean#L51-L107

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_ab.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityBaseChangeProjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open GlobalTheory GlobalTheory.ChainDesc

theorem GlobalTheory.ChainDesc.dvd_of_map_dvd_and_mem_smul_top :
    ∀ (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] [IsDomain A'] [IsIntegrallyClosed A'] [IsDomain B] [Algebra A A'] [Algebra A B] [Algebra.IsIntegral A B] (g : A' →+* B), Function.Injective g → (∀ a, g (algebraMap A A' a) = algebraMap A B a) → (∀ a x : A', g a ∣ g x → a ∣ x) ∧ ∀ (N N' : Type) [AddCommGroup N] [Module A N] [Module.Projective A N] [AddCommGroup N'] [Module A' N'] (e : A' ⊗[A] N ≃ₗ[A'] N') (l : N' →ₛₗ[g] B ⊗[A] N), (∀ y, l (e (1 ⊗ₜ y)) = 1 ⊗ₜ y) → ∀ (a : A') (y : N'), l y ∈ g a • (⊤ : Submodule B (B ⊗[A] N)) → y ∈ a • (⊤ : Submodule A' N') := by sorry
