-- Prove2me | Theorems.hex_24.hex_3f.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_lift_diff
-- name    : GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.lift_diff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:46:51.694867+00:00
-- url     : https://prove2.me/theorems/243f9bb8-a64b-53d7-99a6-dbbcd8f643fe
-- title:
--   Coef Mem Cmp: lift diff
-- statement:
--   The Coef Mem Cmp construction uses the lift diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicOpenRsLe.lean#L158-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicOpenRsLe.lean#L158-L168

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (s : ℕ) {W U : X.Opens}
  (hWU : W ≤ U) {d e : ℕ}

theorem GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.lift_diff {tW : Fin d → Γ(X, W)} {tU : Fin e → Γ(X, U)} {EW : Frame (sP (KS q s {W})) d}
    {εW : Γ(X, W) ≃+* (sP (KS q s {W})).A.obj EW.D} (hW : IsLoc q s tW EW εW)
    {EU : Frame (sP (KS q s {U})) e} {εU : Γ(X, U) ≃+* (sP (KS q s {U})).A.obj EU.D} (hU : IsLoc q s tU EU εU)
    (σW : ∀ T, EW.D ⟶ T) (σU : ∀ T, EU.D ⟶ T) (g : Γ(X, U)) (T : (KS q s {W}).FullSubcategory) :
    (show (sP (KS q s {W})).A.obj T from
      ((sP (KS q s {U})).A.map (σU ((ObjectProperty.ιOfLE (ks_le q s hWU)).obj T))).hom (εU g)) -
      ((sP (KS q s {W})).A.map (σW T)).hom (εW (rs hWU g)) ∈ (sP (KS q s {W})).J.S T := by sorry
