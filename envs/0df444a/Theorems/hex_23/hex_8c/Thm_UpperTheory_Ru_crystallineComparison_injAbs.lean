-- Prove2me | Theorems.hex_23.hex_8c.Thm_UpperTheory_Ru_crystallineComparison_injAbs
-- name    : UpperTheory.Ru.crystallineComparison.injAbs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:20:28.354257+00:00
-- url     : https://prove2.me/theorems/238cb0a3-3ff9-5720-ade4-14fd3721b65f
-- title:
--   crystalline Comparison: inj Abs
-- statement:
--   The crystalline Comparison construction uses the inj Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/VInduction.lean#L266-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/VInduction.lean#L266-L289

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Definitions.hex_30.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison TensorProduct
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
  {R : Per l K} {G : Model l K → Prop} {D : Dat R}
variable {e : EMap G D} {b : BMap G D} {p : PMap G D} {M : Model l K} {a : D.Ch M}

theorem UpperTheory.Ru.crystallineComparison.injAbs : UpperTheory.Ru.crystallineComparison.InjAbs := by sorry
