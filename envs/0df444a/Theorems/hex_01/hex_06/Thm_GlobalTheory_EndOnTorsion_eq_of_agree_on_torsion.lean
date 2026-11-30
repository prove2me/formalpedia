-- Prove2me | Theorems.hex_01.hex_06.Thm_GlobalTheory_EndOnTorsion_eq_of_agree_on_torsion
-- name    : GlobalTheory.EndOnTorsion.eq_of_agree_on_torsion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:02:22.755512+00:00
-- url     : https://prove2.me/theorems/0106d3a4-481b-57d5-a415-5070d4e9e206
-- title:
--   End On Torsion: eq of agree on torsion
-- statement:
--   The End On Torsion construction uses the eq of agree on torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean#L221-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean#L221-L273

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero

theorem GlobalTheory.EndOnTorsion.eq_of_agree_on_torsion {K : Type} [Field K] [IsAlgClosed K] (hA : AmpleSt) (hN : MulNSt)
    (P P' : PolAV (Sp K)) {d M : ℕ} (hM : (M : K) ≠ 0) (hg : 1 ≤ P.g) (hd : 4 ^ P.g * P.g.factorial * d < M ^ 2)
    (hZ : ∀ s : (lbPow P.L (4 * d)).Sec, (∃ j, s.f j ≠ 0) →
      Nat.card {x : baseOver (Sp K) ⟶ P.A // x ^ M = 1 ∧ ¬ ⊤ ≤ x.left ⁻¹ᵁ nonzeroLocus s} ≤
        4 ^ P.g * P.g.factorial * d * M ^ (2 * P.g - 2))
    (f f' : P.A ⟶ P'.A) {I : Type} [Fintype I] (h : I → (P.A.left ⟶ P'.A.left))
    (hsum : pull f.left (4 • cls P'.L P'.isLB) + pull f'.left (4 • cls P'.L P'.isLB) +
      ∑ k, pull (h k) (4 • cls P'.L P'.isLB) = (4 * d) • cls P.L P.isLB)
    (hf : ∀ x : baseOver (Sp K) ⟶ P.A, x ^ M = 1 → x ≫ f = x ≫ f') : f = f' := by sorry
