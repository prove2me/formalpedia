-- Prove2me | Theorems.hex_39.hex_09.Thm_GlobalTheory_BlochKatoAnn_exact_ann
-- name    : GlobalTheory.BlochKatoAnn.exact_ann
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:38:27.322744+00:00
-- url     : https://prove2.me/theorems/39095323-b015-5181-8038-d6e825b30fec
-- title:
--   Bloch Kato Ann: exact ann
-- statement:
--   The Bloch Kato Ann construction uses the exact ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoExactAnnihilatorsPeriodDatum.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoExactAnnihilatorsPeriodDatum.lean#L58-L72

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_83.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPairStatement
import Definitions.hex_7a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupProductFiniteClassesCoboundaryStatement
import Definitions.hex_6b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualityDegreeOneContinuousCocyclesStatement
import Definitions.hex_7f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRhamStatement
import Definitions.hex_2d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFiltrationDualityStatement
import Definitions.hex_51.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoExactAnnihilatorsPeriodDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BlochKatoAnn
variable {k Z Z' : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z']
  [FiniteDimensional k Z] [FiniteDimensional k Z']

theorem GlobalTheory.BlochKatoAnn.exact_ann (β : Z →ₗ[k] Z' →ₗ[k] k) (W : Submodule k Z) (W' : Submodule k Z')
    (hW : LinearMap.ker β ≤ W) (hW' : LinearMap.ker β.flip ≤ W')
    (hort : ∀ a ∈ W, ∀ b ∈ W', β a b = 0)
    (hdim : finrank k W + finrank k W' = finrank k Z + finrank k (LinearMap.ker β.flip)) :
    rorth β W = W' ∧ rorth β.flip W' = W := by sorry
