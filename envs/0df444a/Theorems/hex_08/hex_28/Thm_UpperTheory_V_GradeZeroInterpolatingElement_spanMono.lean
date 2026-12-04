-- Prove2me | Theorems.hex_08.hex_28.Thm_UpperTheory_V_GradeZeroInterpolatingElement_spanMono
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.spanMono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:51:09.420417+00:00
-- url     : https://prove2.me/theorems/08284afe-91b1-5d51-81be-b1689778bf47
-- title:
--   Grade Zero Interpolating Element: span Mono
-- statement:
--   The Grade Zero Interpolating Element construction uses the span Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SpanMono.lean#L463-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SpanMono.lean#L463-L472

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_bc.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresGrZeroIsCOOfMemMaximalIdeal
import Definitions.hex_48.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresMaximalIdealGrZeroEqSupSpanMonomials
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_2f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresNew
import Definitions.hex_44.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresIndep
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanMono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.spanMono :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, D.Fin0 → ∀ w, M.sPart w = Submodule.span c.O (mono M.ru.hom w) := by sorry
