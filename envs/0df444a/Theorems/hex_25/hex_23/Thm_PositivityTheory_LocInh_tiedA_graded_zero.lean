-- Prove2me | Theorems.hex_25.hex_23.Thm_PositivityTheory_LocInh_tiedA_graded_zero
-- name    : PositivityTheory.LocInh.tiedA_graded_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:30.986567+00:00
-- url     : https://prove2.me/theorems/252336cf-f66e-5897-95d1-e6f24f5a96ee
-- title:
--   Loc Inh: tied A graded zero
-- statement:
--   The Loc Inh construction uses the tied A graded zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L71-L88

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))
variable [FiniteDimensional ℚ_[l] K]

theorem PositivityTheory.LocInh.tiedA_graded_zero {x : Per6.BdR l}
    (hxi : x ∈ IsPerfectoidField.fil ℂ_[l] l 0)
    (hx : ∀ σ : Gal(PadicAlgCl l/K), σ • x - x ∈ IsPerfectoidField.fil ℂ_[l] l (0 + 1)) :
    ∃ k : K, x - algebraMap (Per6.BdRp l) (Per6.BdR l) (algClToBdR l k) ∈
      IsPerfectoidField.fil ℂ_[l] l (0 + 1) := by sorry
