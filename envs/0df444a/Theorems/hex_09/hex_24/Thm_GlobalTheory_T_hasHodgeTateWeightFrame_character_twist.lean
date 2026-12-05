-- Prove2me | Theorems.hex_09.hex_24.Thm_GlobalTheory_T_hasHodgeTateWeightFrame_character_twist
-- name    : GlobalTheory.T.hasHodgeTateWeightFrame_character_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:33:01.94551+00:00
-- url     : https://prove2.me/theorems/09249608-382f-52fb-9abc-fe83703c9408
-- title:
--   T: has Hodge Tate Weight Frame character twist
-- statement:
--   The T construction uses the has Hodge Tate Weight Frame character twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasHodgeTateWeightFrameCharacterTwistStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasHodgeTateWeightFrameCharacterTwistStatement.lean#L11-L12

import Mathlib
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwist
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
import Definitions.hex_bb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwistStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasHodgeTateWeightFrame_character_twist : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (_ : LocTied l P AI) (n : Type) [Fintype n] [DecidableEq n] (K K' : FinExt l) (hK : K.1 ≤ K'.1) (r N : ℕ) (hr : 0 < r) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) (w : Fin r → n → ℤ) (χ : ↥(GK K') →* (↥(MaximalUnramifiedExtension l))ˣ) (x : P.R.Bˣ) (a : ℤ), IsRat r ρ → Framed P ρ w → (∀ g : ↥(GK K'), P.actQ (g : GQ l) (x : P.R.B) = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (χ g : ↥(MaximalUnramifiedExtension l)) * x) → P.ιB x ∈ Fil P 1 → P.ιB x ∉ Fil P 2 → (∀ j, 0 < j → j < r * N → ev P j x ∈ Fil P 0 ∧ ev P j x ∉ Fil P 1) → Framed P (GlobalTheory.PMon.Twist.twist hK ρ χ a) (fun (m : Fin (r * N)) j => w ⟨(m : ℕ) % r, Nat.mod_lt _ hr⟩ j + if (m : ℕ) = 0 then a else 0) := by sorry
