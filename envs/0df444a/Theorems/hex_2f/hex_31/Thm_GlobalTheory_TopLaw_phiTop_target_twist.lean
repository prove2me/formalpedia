-- Prove2me | Theorems.hex_2f.hex_31.Thm_GlobalTheory_TopLaw_phiTop_target_twist
-- name    : GlobalTheory.TopLaw.phiTop_target_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:50:58.385898+00:00
-- url     : https://prove2.me/theorems/2f31b93b-2bbd-5a89-a88e-93d872f913af
-- title:
--   Top Law: phi Top target twist
-- statement:
--   The Top Law construction uses the phi Top target twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiTopTargetTwist.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiTopTargetTwist.lean#L78-L86

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_f9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlkDetEqDB
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
open GlobalTheory GlobalTheory.TopLaw

theorem GlobalTheory.TopLaw.phiTop_target_twist : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (m2 : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), R.m = m2 + 2 → ((qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2 → P ∉ Pr.vGs → ∀ (sharp : Bool) (Q : Finset (HeightOneSpectrum (𝓞 X.E))) (hQ : P ∈ Q) (j : GLint X.E (R.N R.m - 1) P) (h : redGL _ P j ∈ (rowTyQ R (mu : Chr X.F X.E X.K) Q ⟨P, hQ⟩).H) (x : HomE X.E (R.N (m2 + 1) + cOf R (m2 + 1)) (R.N R.m - 1)), PhiTop Ch mu sharp m2 P (j.1.toLinearMap ∘ₗ x) * LocE.unitV (resChar (mu : Chr X.F X.E X.K) P)⁻¹ ((LinearEquiv.det j.1 : X.Eˣ) : X.E) = (((rowTyQ R (mu : Chr X.F X.E X.K) Q ⟨P, hQ⟩).lam ⟨_, h⟩ : X.Kˣ) : X.K) * PhiTop Ch mu sharp m2 P x := by sorry
