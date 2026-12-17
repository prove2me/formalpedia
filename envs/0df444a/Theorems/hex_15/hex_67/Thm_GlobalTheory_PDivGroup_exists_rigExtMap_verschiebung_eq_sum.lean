-- Prove2me | Theorems.hex_15.hex_67.Thm_GlobalTheory_PDivGroup_exists_rigExtMap_verschiebung_eq_sum
-- name    : GlobalTheory.PDivGroup.exists_rigExtMap_verschiebung_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:37:09.531613+00:00
-- url     : https://prove2.me/theorems/1567328e-1f4e-57be-9667-6ce15098ec59
-- title:
--   PDiv Group: exists rig Ext Map verschiebung eq sum
-- statement:
--   The PDiv Group construction uses the exists rig Ext Map verschiebung eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleHomDualExtendsIntegral.lean#L58-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleHomDualExtendsIntegral.lean#L58-L85

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_6b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleHomDualExtendsIntegral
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {G H : PDivGroup p R}

theorem GlobalTheory.PDivGroup.exists_rigExtMap_verschiebung_eq_sum {S : Type} [CommRing S] (hR : (p : R) = 0) (hS : (p : S) = 0)
    {σ : R →+* S} {G' A : PDivGroup p S} (s : SemiHom σ G' G) (κ : G' ⟶ A)
    (hκ : Function.Bijective (omegaMap _ _ κ)) {x : A.RigExt} {z : G.RigExt} (hz : rigExtMap κ x = s.rig z) :
    ∃ (n : ℕ) (r : Fin n → R) (u : Fin n → A.omega) (θ : Fin n → G.omega),
      (∀ i, omegaMap _ _ κ (u i) = s.omega (θ i)) ∧
      rigExtMap (verschiebung hS A) x = ∑ i, σ (r i) • (frobProj hS A).rig (A.rigOfOmega (u i)) := by sorry
