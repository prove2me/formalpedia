-- Prove2me | Theorems.hex_3e.hex_48.Thm_UpperTheory_V_Ws_Pt_psi_cont
-- name    : UpperTheory.V.Ws.Pt.psi_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:43:29.981599+00:00
-- url     : https://prove2.me/theorems/3e48ef52-b344-5133-8283-2ccefa3c51d7
-- title:
--   Pt: psi cont
-- statement:
--   The Pt construction uses the psi cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeCont.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeCont.lean#L62-L67

import Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeMemDec
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_dc.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeCont
import Theorems.hex_64.hex_c5.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_psi_cont
import Theorems.hex_78.hex_84.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_psi_cont
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c5.hex_3c.Thm_PI_WBL_Cv_psi_cont
import Theorems.hex_21.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_psi_cont
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pt

theorem UpperTheory.V.Ws.Pt.psi_cont {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] {s : W.HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : W.Resid V.frame c.O n} {B : W.UniversalOrdinaryDeterminantRing r}
    (x : B.Pt) (v : W.Vl l L) (i : Fin n) : Continuous (x.psi v i) := by sorry
