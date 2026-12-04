-- Prove2me | Theorems.hex_0c.hex_8e.Thm_P2M_Formalism_L2_SG_Pf_NcVal_VolUL_volTProdU_of__72227fdc452f
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_VolUL_volTProdU_of__72227fdc452f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:09.522124+00:00
-- url     : https://prove2.me/theorems/0c8e7c1f-150b-5066-90d8-3ef5428579bf
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Vol UL vol TProd U of  72227fdc452f: P2 M Formalism L2 SG Pf Nc Val Vol UL vol TProd U of  72227fdc452f
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Vol UL vol TProd U of  72227fdc452f construction uses the P2 M Formalism L2 SG Pf Nc Val Vol UL vol TProd U of  72227fdc452f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolULeaf.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolULeaf.lean#L181-L186

import Mathlib
import Definitions.hex_d2.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHaar
import Definitions.hex_0f.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTProd
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUL
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal NNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcVal_VolUL_volTProdU_of__72227fdc452f (hψ : IsCharAF F ψ) (hfin : Module.finrank F E = 2) (hann : AnnAt (E := E) ψ v)
    (hd : absV v (dV v) = 1) {g : ℕ} (hg0 : g ≠ 0) (hg : absV v (g : Fv F v) = (g : ℝ)⁻¹) (r : ℕ) :
    VolTProdU (E := E) ψ v g r := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«VolUL».«volTProdU_of'» := P2M_Formalism_L2_SG_Pf_NcVal_VolUL_volTProdU_of__72227fdc452f
