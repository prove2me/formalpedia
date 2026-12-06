-- Prove2me | Theorems.hex_29.hex_d1.Thm_GlobalTheory_HeightDefinite_Generic_exists_reading_densK_nrmTieU
-- name    : GlobalTheory.HeightDefinite.Generic.exists_reading_densK_nrmTieU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:27:37.047006+00:00
-- url     : https://prove2.me/theorems/29d13e79-e038-5a92-bb09-137f90395c3d
-- title:
--   Generic: exists reading dens K nrm Tie U
-- statement:
--   The Generic construction uses the exists reading dens K nrm Tie U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsReadingDensKNrmTieU.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsReadingDensKNrmTieU.lean#L76-L94

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupPTGePf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspRestrictCompInt
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_25.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PnContinuous
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsReadingDensKNrmTieU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.HeightDefinite GlobalTheory.HeightDefinite.Generic

theorem GlobalTheory.HeightDefinite.Generic.exists_reading_densK_nrmTieU : ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (hj : InR D j), ∀ (fn : ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ), GlobalTheory.FrameNorm.FnPin (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (xiR D) fn → ∀ (hG : GenFrEx (T.Q.Xo j) T.Q.c) (yP : ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∀ P : Om Z →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt (sgOf P))), (∀ Z, CBase hG Z (yP Z)) → ∃ pt : ∀ (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ), SupPtAt (Tc := T) j (goodOf T.Q.c (sgOf P)), (∀ (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ) a n, Dom a n → ∀ F ∈ sec (T.Q.Xo j) T.Q.c a n, nrmC fn (yP Z) (wtZ a n) (valC hG a n F Z) P = recNrm (T.U j (goodOf T.Q.c (sgOf P))) (xiR D) a n F (pt Z P).1 (pt Z P).2.1) ∧ (∀ ka : WeightFamilies.Wt D j, DensK h j hG ka pt) ∧ ∀ (N : ℕ) (wR : Fin (N + 1) → T.R j) (uL : WtR D.host.E) (etR : T.R j) (uet : WtR D.host.E), Dom uL.1 uL.2 → Dom uet.1 uet.2 → (∀ k, wR k ∈ sec (T.Q.Xo j) T.Q.c uL.1 uL.2) → etR ∈ sec (T.Q.Xo j) T.Q.c uet.1 uet.2 → NrmTieU hG fn yP (T.U j) (xiR D) wR uL etR uet := by sorry
