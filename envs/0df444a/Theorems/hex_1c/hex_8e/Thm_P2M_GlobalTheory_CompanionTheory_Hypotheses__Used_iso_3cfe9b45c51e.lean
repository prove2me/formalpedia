-- Prove2me | Theorems.hex_1c.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_iso_3cfe9b45c51e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_iso_3cfe9b45c51e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:15:17.963475+00:00
-- url     : https://prove2.me/theorems/1c8e5763-9f2e-5648-8ca8-b7086b7c0d10
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Used iso 3cfe9b45c51e: P2 M Global Theory Companion Theory Hypotheses  Used iso 3cfe9b45c51e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Used iso 3cfe9b45c51e construction uses the P2 M Global Theory Companion Theory Hypotheses  Used iso 3cfe9b45c51e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BaseChangeSpehOfDiscreteSeries.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BaseChangeSpehOfDiscreteSeries.lean#L43-L46

import Mathlib
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRepIsobaricDecomposition
import Definitions.hex_c3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BaseChangeSpehOfDiscreteSeries
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Used
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_iso_3cfe9b45c51e (H : GlobalTheory.CompanionTheory.Hypotheses₂.DiscreteSpectrumUsed) {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    {N a d : ℕ} (hN : 1 ≤ N) {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) {π π' : CuspSub E a} (h : IsNormalised π)
    (h' : IsNormalised π') (e : IsSpehOf V π d) (e' : IsSpehOf V π' d) : π.Iso π' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Used».«iso» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_iso_3cfe9b45c51e
