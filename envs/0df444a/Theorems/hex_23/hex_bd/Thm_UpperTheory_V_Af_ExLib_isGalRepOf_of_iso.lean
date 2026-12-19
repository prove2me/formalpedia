-- Prove2me | Theorems.hex_23.hex_bd.Thm_UpperTheory_V_Af_ExLib_isGalRepOf_of_iso
-- name    : UpperTheory.V.Af.ExLib.isGalRepOf_of_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:40:08.179673+00:00
-- url     : https://prove2.me/theorems/23bd106e-13c7-5555-86c7-5d2117ca2d16
-- title:
--   Ex Lib: is Gal Rep Of of iso
-- statement:
--   The Ex Lib construction uses the is Gal Rep Of of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsGalRepOfOfIso.lean#L130-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsGalRepOfOfIso.lean#L130-L148

import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_54.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SatOfFixed
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_0f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsGalRepOfOfIso
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
open TensorProduct Module GlobalTheory.CoeffExt
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.ExLib
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] {m : ℕ}

theorem UpperTheory.V.Af.ExLib.isGalRepOf_of_iso [NumberField E] [IsAlgClosure E Ω] [IsCMField E] {π : CuspSub E m}
    {χ : HChar (maximalRealSubfield E)} {ι : Qbar l ≃+* ℂ} {r r' : G E Ω →* GL (Fin m) (Qbar l)} {wt : ℤ}
    {HT : (E →+* Qbar l) → Multiset ℤ} (H : IsGalRepOf π χ ι r wt HT) (hs : IsSSRep r') (h : RepIso r r') :
    IsGalRepOf π χ ι r' wt HT := by sorry
