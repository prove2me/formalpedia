-- Prove2me | Theorems.hex_47.hex_ab.Thm_GlobalTheory_RingChain_Exist_pi_modIso
-- name    : GlobalTheory.RingChain.Exist.pi_modIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:57:46.69759+00:00
-- url     : https://prove2.me/theorems/47ab0ad5-56eb-589a-8488-f21785655596
-- title:
--   Exist: pi mod Iso
-- statement:
--   The Exist construction uses the pi mod Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainExists.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainExists.lean#L103-L113

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneSmulMemBase
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSemilinearCompatibleStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalarsStatement
import Definitions.hex_ee.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReductionStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximationStatement
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.Exist
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
variable {A R : Type} [CommRing A] [CommRing R] {σ : A →+* R} {M N M' N' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
variable [Algebra A R]

theorem GlobalTheory.RingChain.Exist.pi_modIso {a : A} {g : R} (hg : algebraMap A R a = g) (h : ModIso R a) (n : ℕ) :
    (∀ x, x ∈ baseOf a n ↔ piMap (algebraMap A R) _ x ∈ baseOf g n) ∧
      ∀ z, ∃ x, z - piMap (algebraMap A R) _ x ∈ baseOf g n := by sorry
