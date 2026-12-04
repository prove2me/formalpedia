-- Prove2me | Theorems.hex_46.hex_eb.Thm_GlobalTheory_CurveNbhdKill_onePoint
-- name    : GlobalTheory.CurveNbhdKill.onePoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:38:19.947323+00:00
-- url     : https://prove2.me/theorems/46eba555-d92e-57f5-bdbd-0bd6f4ec0f99
-- title:
--   Curve Nbhd Kill: one Point
-- statement:
--   The Curve Nbhd Kill construction uses the one Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalVanishingCohomology.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalVanishingCohomology.lean#L54-L65

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_85.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtaleStatement
import Definitions.hex_cd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldAtPrimeIsSepClosedOfFiniteTypeStatement
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DedekindPowerLocalization
import Definitions.hex_f8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalizationStatement
import Definitions.hex_e0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNeighbourhoodKillsClass
import Definitions.hex_0a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationQuotientsAgree
import Definitions.hex_03.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalContaining
import Definitions.hex_a7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContrAtEqComapMap
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalVanishingCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
noncomputable section
open GlobalTheory GlobalTheory.CurveNbhdKill
variable (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

theorem GlobalTheory.CurveNbhdKill.onePoint (hq : IsUnit (q : k)) (f : B) (hf : f ≠ 0) (m i : ℤ) (hm : 1 ≤ m) (y : Ht q (sp B) m i)
    (P : Ideal B) (hP : P.IsMaximal) (hfP : f ∈ P) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A) (_ : Algebra.Etale B A),
      (∀ a : A, ∃ b : B, a - algebraMap B A b ∈ Ideal.span {algebraMap B A f}) ∧
      (∀ b : B, algebraMap B A b ∈ Ideal.span {algebraMap B A f} ↔ b ∈ locKer f P hP.isPrime) ∧
      pull _ (spMap (algebraMap B A)) _ _ y = 0 := by sorry
