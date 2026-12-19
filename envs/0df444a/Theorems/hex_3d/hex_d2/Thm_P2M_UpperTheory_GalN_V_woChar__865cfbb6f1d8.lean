-- Prove2me | Theorems.hex_3d.hex_d2.Thm_P2M_UpperTheory_GalN_V_woChar__865cfbb6f1d8
-- name    : P2M_UpperTheory_GalN_V_woChar__865cfbb6f1d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:15:43.081093+00:00
-- url     : https://prove2.me/theorems/3dd24947-91e4-5018-a566-7b4c34336898
-- title:
--   P2 M Upper Theory Gal N V wo Char  865cfbb6f1d8: P2 M Upper Theory Gal N V wo Char  865cfbb6f1d8
-- statement:
--   The P2 M Upper Theory Gal N V wo Char  865cfbb6f1d8 construction uses the P2 M Upper Theory Gal N V wo Char  865cfbb6f1d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharPolCharCongr.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharPolCharCongr.lean#L44-L45

import Definitions.hex_fa.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_LocDefs
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_84.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharPolCharCongr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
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
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} {l : ℕ} [Fact l.Prime] {n : ℕ}
  {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL (Fin n) (Qbar l)} {y : WD h}

theorem P2M_UpperTheory_GalN_V_woChar__865cfbb6f1d8 (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) {r' : G E Ω →* GL (Fin n) (Qbar l)} {z : WD h} (hz : z.lpDim = 1)
    (e : IsWDOf ι r' ((wdOf h hl ι r).lpChar z)) (k : WDN ι r y) : WDN ι r' (y.lpChar z) := by sorry

alias «UpperTheory».«GalN».«V».«woChar'» := P2M_UpperTheory_GalN_V_woChar__865cfbb6f1d8
