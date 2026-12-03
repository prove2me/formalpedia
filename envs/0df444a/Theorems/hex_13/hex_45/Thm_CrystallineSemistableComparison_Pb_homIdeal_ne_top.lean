-- Prove2me | Theorems.hex_13.hex_45.Thm_CrystallineSemistableComparison_Pb_homIdeal_ne_top
-- name    : CrystallineSemistableComparison.Pb.homIdeal_ne_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:49.600447+00:00
-- url     : https://prove2.me/theorems/1345cf23-e23d-50c8-8d43-52f2ac83a5a6
-- title:
--   Pb: hom Ideal ne top
-- statement:
--   The Pb construction uses the hom Ideal ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PreimageBasicOpenNonempty.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PreimageBasicOpenNonempty.lean#L27-L30

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_50.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalZeroOfMemHomogeneousIdeal
import Definitions.hex_11.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealNeTopStatement
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealComponentMemStatement
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_23.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenNonemptyOfNeZeroStatement
import Definitions.hex_37.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PreimageBasicOpenNonempty
import Theorems.hex_7a.hex_07.Thm_GlobalTheory_CompanionTheory_GeoNetop_homIdeal_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N)

theorem CrystallineSemistableComparison.Pb.homIdeal_ne_top [Nonempty X] : homIdeal i ≠ ⊤ := by sorry
