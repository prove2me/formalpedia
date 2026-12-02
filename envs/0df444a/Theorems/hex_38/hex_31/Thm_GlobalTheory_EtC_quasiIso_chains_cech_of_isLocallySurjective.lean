-- Prove2me | Theorems.hex_38.hex_31.Thm_GlobalTheory_EtC_quasiIso_chains_cech_of_isLocallySurjective
-- name    : GlobalTheory.EtC.quasiIso_chains_cech_of_isLocallySurjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:38.263138+00:00
-- url     : https://prove2.me/theorems/3831d206-1468-5776-9db8-04fa042c6bb5
-- title:
--   Et C: quasi Iso chains cech of is Locally Surjective
-- statement:
--   The Et C construction uses the quasi Iso chains cech of is Locally Surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoChainsCechOfIsLocallySurjective.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoChainsCechOfIsLocallySurjective.lean#L8-L13

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoCechNerveChainsOfEtaleLocallySurjectiveStatement
import Definitions.hex_ae.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.quasiIso_chains_cech_of_isLocallySurjective : ∀ (R : Type) [CommRing R] (P Q : PSh) (f : P ⟶ Q),
    Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} f →
    QuasiIso ((chains R).map (show ((Arrow.mk f).cechNerve : Spc) ⟶ disc.obj Q from
      (Arrow.mk f).augmentedCechNerve.hom)) := by sorry
