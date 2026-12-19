-- Prove2me | Theorems.hex_06.hex_74.Thm_P2M_UpperTheory_Gal_Gen_Loc_cAll_fin__e7c47ac998e0
-- name    : P2M_UpperTheory_Gal_Gen_Loc_cAll_fin__e7c47ac998e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:24:04.086529+00:00
-- url     : https://prove2.me/theorems/06741201-55d9-5d02-918a-c2920932bd08
-- title:
--   P2 M Upper Theory Gal Gen Loc c All fin  e7c47ac998e0: P2 M Upper Theory Gal Gen Loc c All fin  e7c47ac998e0
-- statement:
--   The P2 M Upper Theory Gal Gen Loc c All fin  e7c47ac998e0 construction uses the P2 M Upper Theory Gal Gen Loc c All fin  e7c47ac998e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/CAllFin.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/CAllFin.lean#L182-L186

import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_LocRho
import Definitions.hex_b3.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundTheorem
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WtSizeOver
import Definitions.hex_f4.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_CAllFin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW OverPair wtSizeOver)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen UpperTheory.Gal.Gen.Loc

theorem P2M_UpperTheory_Gal_Gen_Loc_cAll_fin__e7c47ac998e0 {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {c : UA E n}
    (hc : c ∈ finU E n) : cAll c = 1 := by sorry

alias «UpperTheory».«Gal».«Gen».«Loc».«cAll_fin'» := P2M_UpperTheory_Gal_Gen_Loc_cAll_fin__e7c47ac998e0
