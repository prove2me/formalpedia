-- Prove2me | Theorems.hex_25.hex_04.Thm_GlobalTheory_RaynaudPDiv_exists_dual_tate
-- name    : GlobalTheory.RaynaudPDiv.exists_dual_tate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:03:59.06308+00:00
-- url     : https://prove2.me/theorems/2504e3be-6418-54d1-ba35-d31cb042bc93
-- title:
--   Raynaud PDiv: exists dual tate
-- statement:
--   The Raynaud PDiv construction uses the exists dual tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L111-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L111-L149

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.KernelNoTorsion
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudPDiv

theorem GlobalTheory.RaynaudPDiv.exists_dual_tate : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] (G : PDivGroup p O) (t : G.TorsionTower A) (χ : Tv A p), ∃ c : G.dual.Tate, ∀ (n : ℕ) (B : Type) [CommRing B] [Algebra O B] (φ : G.A n →ₐ[O] B) (w : specO O B ⟶ torsion A (p ^ n)), w ≫ torsion.ι A (p ^ n) = spOver φ ≫ t.y n → φ (charElem c n) = (unitOf (w ≫ χ.χ n) : B) := by sorry
