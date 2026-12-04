-- Prove2me | Theorems.hex_0e.hex_85.Thm_GlobalTheory_TraceConjWeil_dense_frob_prime_to
-- name    : GlobalTheory.TraceConjWeil.dense_frob_prime_to
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:24:48.663316+00:00
-- url     : https://prove2.me/theorems/0e853171-c2fe-5140-a64b-2c06b26c36a0
-- title:
--   Trace Conj Weil: dense frob prime to
-- statement:
--   The Trace Conj Weil construction uses the dense frob prime to property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleConjOfTraceEqual.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleConjOfTraceEqual.lean#L20-L40

import Mathlib
import Definitions.hex_a2.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__LocalGlobalAboveL_e35a00980d07d265
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TraceConjWeil

theorem GlobalTheory.TraceConjWeil.dense_frob_prime_to (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] :
    Dense {σ : G E Ω | ∃ w : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∉ w.asIdeal ∧
      ∃ B : ValuationSubring Ω, IsPlaceOver B w ∧ IsFrob B (normV w) σ} := by sorry
