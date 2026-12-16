-- Prove2me | Theorems.hex_27.hex_e3.Thm_GlobalTheory_CellPw_rowInf_tl
-- name    : GlobalTheory.CellPw.rowInf_tl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:19.259714+00:00
-- url     : https://prove2.me/theorems/27e3a883-79c8-5de3-8ddd-07524792b0e2
-- title:
--   Cell Pw: row Inf tl
-- statement:
--   The Cell Pw construction uses the row Inf tl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellIdentityRankinSelbergTorusTranslate.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellIdentityRankinSelbergTorusTranslate.lean#L21-L27

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_91.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowSubSingleNotMemLatticeOfNegExponentStatement
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowDiagonalMulMemLatticeIffStatement
import Definitions.hex_c4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMirabolicWhittakerReductionCellStatement
import Definitions.hex_05.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleModuleDetDiagonalUniformiserMulStatement
import Definitions.hex_5d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalLocalFactorNormSqStatement
import Definitions.hex_c0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellIdentityRankinSelbergTorusTranslate
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.CellPw
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CellPw.rowInf_tl [IsTotallyComplex E] {n : ℕ} (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), (w.adicCompletion E)ˣ)
    (l : HeightOneSpectrum (𝓞 E) →₀ (Fin n → ℤ)) (g : GA E n) (r : Fin n) :
    (fun i => pInf E ((GlobalTheory.CellDec.tl n ϖ l * g).val r i)) = fun i => pInf E (g.val r i) := by sorry
