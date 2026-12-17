-- Prove2me | Theorems.hex_13.hex_ac.Thm_GlobalTheory_CotIndep_linearIndependent_toCotangent
-- name    : GlobalTheory.CotIndep.linearIndependent_toCotangent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:09:17.151908+00:00
-- url     : https://prove2.me/theorems/13acc6d7-f444-58ef-b098-20de3d108a21
-- title:
--   Cot Indep: linear Independent to Cotangent
-- statement:
--   The Cot Indep construction uses the linear Independent to Cotangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentCotangentOfIsTopFormFrameOfVani.lean#L34-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentCotangentOfIsTopFormFrameOfVani.lean#L34-L79

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_df.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianSectionIsUnitGermOfLocalIso
import Definitions.hex_71.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentCotangentOfIsTopFormFrameOfVani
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
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
open GlobalTheory GlobalTheory.CotIndep
open IsLocalRing TensorProduct

theorem GlobalTheory.CotIndep.linearIndependent_toCotangent {k A P : Type*} [CommRing k] [CommRing A] [CommRing P]
    [IsLocalRing P] (α : k →+* A) (ρ : A →+* P)
    (hρ : letI := ρ.toAlgebra; Algebra.FormallyEtale A P) {n : ℕ} (z : Fin n → A)
    (hω : IsFreeGen A (dForm α z)) (J : Finset (Fin n))
    (hz : ∀ j : J, ρ (z j) ∈ maximalIdeal P) :
    LinearIndependent (ResidueField P)
      (fun j : J => ((maximalIdeal P).toCotangent ⟨ρ (z j), hz j⟩ : CotangentSpace P)) := by sorry
