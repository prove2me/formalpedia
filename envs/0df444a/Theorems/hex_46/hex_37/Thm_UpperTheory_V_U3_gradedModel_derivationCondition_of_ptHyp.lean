-- Prove2me | Theorems.hex_46.hex_37.Thm_UpperTheory_V_U3_gradedModel_derivationCondition_of_ptHyp
-- name    : UpperTheory.V.U3.gradedModel_derivationCondition_of_ptHyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:39.697279+00:00
-- url     : https://prove2.me/theorems/463707a3-9e2b-5571-89c4-936405614e6e
-- title:
--   U3: graded Model derivation Condition of pt Hyp
-- statement:
--   The U3 construction uses the graded Model derivation Condition of pt Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GradedModelDerivationConditionOfPtHyp.lean#L111-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GradedModelDerivationConditionOfPtHyp.lean#L111-L228

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_50.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelSigns
import Definitions.hex_6e.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanDet
import Definitions.hex_88.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormCob
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
import Definitions.hex_56.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelDerivationConditionOfPtHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV

theorem UpperTheory.V.U3.gradedModel_derivationCondition_of_ptHyp :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {η : Γ →* ℤˣ} {Ψ : Γ →* (c.O)ˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
      {U : Univ (GCond.noCondition c.O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁) (M : Model S (PadicAlgCl l)), l ≠ 2 → Marks η Ψ cc g₁ →
      M2 M.𝒜 M.Q.ideal → PtHyp η S.r.hom M.x₀ → M4 M.𝒜 (PadicAlgCl l) M.Q.ideal := by sorry
