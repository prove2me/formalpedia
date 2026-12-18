-- Prove2me | Theorems.hex_1f.hex_7e.Thm_GlobalTheory_T_cartier_divisor_class_eq_of_local
-- name    : GlobalTheory.T.cartier_divisor_class_eq_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:00:54.860462+00:00
-- url     : https://prove2.me/theorems/1f7ea8d0-0500-5ca7-924e-e9c1ada6c45f
-- title:
--   T: cartier divisor class eq of local
-- statement:
--   The T construction uses the cartier divisor class eq of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDivisorClassEqOfLocalStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDivisorClassEqOfLocalStatement.lean#L11-L12

import Mathlib
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDivisorClassEqOfLocal
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_3f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDivisorClassEqOfLocalStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartier_divisor_class_eq_of_local : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : Vert.Model O) (P P' : VertDiv B), (∀ x : B.X, ∃ (V : B.X.Opens) (i : P.M.ι) (j : P'.M.ι) (hi : V ≤ P.M.U i) (hj : V ≤ P'.M.U j) (u : Γ(B.X, V)ˣ), x ∈ V ∧ P'.eqn j (inf_le_inf_left B.gen hj) = resG B.X inf_le_right u.val * P.eqn i (inf_le_inf_left B.gen hi)) → P.cls = P'.cls := by sorry
