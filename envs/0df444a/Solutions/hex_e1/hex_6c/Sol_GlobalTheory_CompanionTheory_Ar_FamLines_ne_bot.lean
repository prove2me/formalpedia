-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamLines.ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:19.026877+00:00
-- url     : https://prove2.me/submissions/cb99a87f-9b45-4873-a601-8ea4bbfc0ef3

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_ee.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFractionStatement
import Definitions.hex_74.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFactsStatement
import Definitions.hex_6e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineLatticeFamilyModelStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_20.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelChern
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamLines
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {V : Type} [AddCommGroup V] [Module Ω V]
namespace GlobalTheory.CompanionTheory.Ar.FamLines
theorem _root_.solution {R : Subalgebra o Ω} {L : AddSubgroup V} (h : LocFree R 1 L) : L ≠ ⊥ := by
  obtain ⟨-, k, f, c, -, -, hs, hb⟩ := h
  have hex : ∃ l, f l ≠ 0 := by
    by_contra hn
    push Not at hn
    simp [hn] at hs
  obtain ⟨l, hl⟩ := hex
  obtain ⟨b, hli, -, hb⟩ := hb l
  obtain ⟨m, hm⟩ := (hb (b 0)).2 ⟨fun _ => 1, fun _ => ⟨0, by simp⟩, by simp⟩
  rintro rfl
  exact smul_ne_zero (pow_ne_zero m hl) (hli.ne_zero 0) (AddSubgroup.mem_bot.1 hm)
end GlobalTheory.CompanionTheory.Ar.FamLines
