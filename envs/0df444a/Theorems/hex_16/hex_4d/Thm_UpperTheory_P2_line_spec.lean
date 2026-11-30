-- Prove2me | Theorems.hex_16.hex_4d.Thm_UpperTheory_P2_line_spec
-- name    : UpperTheory.P2.line_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:24.561123+00:00
-- url     : https://prove2.me/theorems/164d25d0-8294-572f-bd6c-bbf7f228d1a0
-- title:
--   P2: line spec
-- statement:
--   The P2 construction uses the line spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L91-L99

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2

theorem UpperTheory.P2.line_spec {Y : Spc} {N : ℕ} (ℓ : Y ⟶ Dv N) {T : Scheme.{0}} (x : Sx Y 1 T) :
    (vx (x.map ℓ) 0).1 = (lineUnit (ℓ ≫ Dv.line N) x : Γ(T, ⊤)) • (vx (x.map ℓ) 1).1 := by sorry
