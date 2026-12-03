-- Prove2me | Theorems.hex_00.hex_cf.Thm_GlobalTheory_PD_mOm_injective_and_omB
-- name    : GlobalTheory.PD.mOm_injective_and_omB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:22:56.553453+00:00
-- url     : https://prove2.me/theorems/00cf4a0a-3c3f-57a2-8f87-15cbe97afb36
-- title:
--   PD: m Om injective and om B
-- statement:
--   The PD construction uses the m Om injective and om B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RiemannFormHermitianLattice.lean#L23-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RiemannFormHermitianLattice.lean#L23-L83

import Mathlib
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_59.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraEqRangeExteriorPower
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RiemannFormHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD

theorem GlobalTheory.PD.mOm_injective_and_omB (k K A : Type) [Field k] [Field K] [Algebra k K] [CommRing A]
    [Algebra k A] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] [Algebra.Smooth k A]
    (B : Subalgebra k K) (hB : ∀ y, y ∈ B ↔ ∃ f : A, algebraMap A K f = y) (q : ℕ) :
    Function.Injective ((semiHom_algebraMap k A K).mOm q) ∧
      ∀ y : DR k K, y ∈ omB k K B q ↔
        ∃ z : Om k A q, ((semiHom_algebraMap k A K).mOm q z : DR k K) = y := by sorry
