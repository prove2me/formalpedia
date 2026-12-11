-- Prove2me | Theorems.hex_2c.hex_13.Thm_GlobalTheory_T_canonicalRigidifiedExtension_deRhamClass_add_smul
-- name    : GlobalTheory.T.canonicalRigidifiedExtension_deRhamClass_add_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:13:40.234424+00:00
-- url     : https://prove2.me/theorems/2c132903-7216-52a5-b9e4-b456d7cab705
-- title:
--   T: canonical Rigidified Extension de Rham Class add smul
-- statement:
--   The T construction uses the canonical Rigidified Extension de Rham Class add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionDeRhamClassAddSmulStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionDeRhamClassAddSmulStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionDeRhamClassAddSmul
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionDeRhamClassAddSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.canonicalRigidifiedExtension_deRhamClass_add_smul : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R) (t : G.TorsionTower A), (∀ (c c' : primDR A) (x x' : G.RigExt), IsCan t c x → IsCan t c' x' → IsCan t (c + c') (x + x')) ∧ ∀ (r : R) (c : primDR A) (x : G.RigExt), IsCan t c x → IsCan t (r • c) (r • x) := by sorry
