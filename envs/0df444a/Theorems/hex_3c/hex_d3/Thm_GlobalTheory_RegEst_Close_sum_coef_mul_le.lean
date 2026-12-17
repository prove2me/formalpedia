-- Prove2me | Theorems.hex_3c.hex_d3.Thm_GlobalTheory_RegEst_Close_sum_coef_mul_le
-- name    : GlobalTheory.RegEst.Close.sum_coef_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:49.862417+00:00
-- url     : https://prove2.me/theorems/3cd37a70-f330-510e-b436-217d1cb95091
-- title:
--   Close: sum coef mul le
-- statement:
--   The Close construction uses the sum coef mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosePartOfSizeLowClose.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosePartOfSizeLowClose.lean#L19-L45

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InSOfParts
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosePartOfSizeLowClose
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.ShFam
open GlobalTheory GlobalTheory.RegEst GlobalTheory.RegEst.Close

theorem GlobalTheory.RegEst.Close.sum_coef_mul_le {ι : Type} [Fintype ι] {N : ℕ} (u : ι → Fin N → ℝ) (hu : Dom u) (f : ι → Fin N → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (h₀ : ∀ τ (i : Fin N), ¬ (i : ℕ) + 1 < N → f τ i = 0)
    (hf : ∀ τ (i : Fin N), (i : ℕ) + 1 < N → f τ i ≤ B) :
    ∑ τ, ∑ i, coef u τ i * f τ i ≤ 2 * ((Fintype.card ι : ℝ) * N) * ‖u‖ * B := by sorry
