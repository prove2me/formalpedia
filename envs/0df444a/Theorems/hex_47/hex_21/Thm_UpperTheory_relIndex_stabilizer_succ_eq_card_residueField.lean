-- Prove2me | Theorems.hex_47.hex_21.Thm_UpperTheory_relIndex_stabilizer_succ_eq_card_residueField
-- name    : UpperTheory.relIndex_stabilizer_succ_eq_card_residueField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:14.031761+00:00
-- url     : https://prove2.me/theorems/472115a7-6761-5adb-817d-4094fe291fac
-- title:
--   Upper Theory: rel Index stabilizer succ eq card residue Field
-- statement:
--   The Upper Theory construction uses the rel Index stabilizer succ eq card residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerSuccEqCardResidueField.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerSuccEqCardResidueField.lean#L160-L180

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_11.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RelIndexStabilizerSuccEqCardResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.relIndex_stabilizer_succ_eq_card_residueField :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → ∀ m : ℕ, 1 ≤ m → (Hu O (yy π (m + 1) x)).relIndex (Hu O (yy π m x)) = Nat.card (IsLocalRing.ResidueField O) := by sorry
