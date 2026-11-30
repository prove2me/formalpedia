-- Prove2me | Theorems.hex_31.hex_a9.Thm_GlobalTheory_SUTrunc_tendsto_idem
-- name    : GlobalTheory.SUTrunc.tendsto_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:50.501793+00:00
-- url     : https://prove2.me/theorems/31a9ec24-e7f7-5a80-9d2e-54a0741f00cf
-- title:
--   SUTrunc: tendsto idem
-- statement:
--   The SUTrunc construction uses the tendsto idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L69-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L69-L95

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SUTrunc
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SUTrunc.tendsto_idem (η : Finset (HeightOneSpectrum (𝓞 F)) → AF F)
    (hη : ∀ T, IsPlacesIdem Finset.univ T (η T)) : Tendsto η atTop (𝓝 1) := by sorry
