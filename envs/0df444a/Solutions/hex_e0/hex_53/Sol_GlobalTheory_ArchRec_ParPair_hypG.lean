-- Prove2me | solution 1 for GlobalTheory.ArchRec.ParPair.hypG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:02.358872+00:00
-- url     : https://prove2.me/submissions/257c4831-683a-4f35-b160-71522af9f74b

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_ArchRec_ParPair_gapGe
import Theorems.hex_3e.hex_21.Thm_GlobalTheory_ArchRec_ParPair_length_al
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_ArchRec_ParPair_length_de
import Theorems.hex_6b.hex_23.Thm_GlobalTheory_ArchRec_ParPair_num_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ParPair
variable {R : Ranks} (h : HCParam R)
variable (i : Fin R.m)
theorem solution {N : ℕ} (hN : R.rankX' + 1 ≤ N)
    (hg : ∀ hi : i.1 + 1 < R.m, (R.t : ℚ) + 2 * (N : ℚ) ^ 3 + 1 ≤ h.b ⟨i.1 + 1, hi⟩ - h.b i) :
    HypG R.t (al h i) [] [] (de h i) := by
  have G := gapGe h i hg
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have hi := i.2
  have ht := R.rank_add_five_le
  unfold Ranks.rankX' Ranks.r at hN
  have h1 : 1 * R.t ≤ R.m * R.t := Nat.mul_le_mul_right _ (by omega)
  have h2 : R.m * 8 ≤ R.m * R.t := Nat.mul_le_mul_left _ (by omega)
  have ht0 : (0 : ℝ) ≤ R.t := by positivity
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hl1 := length_al h i
  have hl2 := length_de h i
  refine ⟨fun a b hab => lt_of_lt_of_le ?_ (G a b hab), ?_, fun a b hab => le_trans ?_ (G a b hab)⟩
  · have : (((al h i).length + ([] : List ℚ).length + ([] : List ℚ).length + (de h i).length + R.t : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by simp only [List.length_nil]; omega)
    have h3 := pow_le_pow_left₀ (by positivity) this 3
    refine h3.trans_lt ?_
    push_cast
    linarith
  · rintro (a | a) (b | b) hab
    · exact absurd (by simp [sameBlock]) hab
    · exact absurd b.2 (by simp)
    · exact absurd a.2 (by simp)
    · exact absurd a.2 (by simp)
  · refine (num_bound (m := R.m) (N := N) (by simp only [List.length_nil]; omega)
      ((min_le_right _ _).trans (by simp only [List.length_nil]; omega)) (by omega)).trans ?_
    push_cast
    linarith
