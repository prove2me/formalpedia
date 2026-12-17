-- Prove2me | Theorems.hex_20.hex_0c.Thm_UpperTheory_Gal_Lim_powSatU_eq
-- name    : UpperTheory.Gal.Lim.powSatU_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:48.294227+00:00
-- url     : https://prove2.me/theorems/200c5534-9225-5d26-9cea-8549a890cb1c
-- title:
--   Lim: pow Sat U eq
-- statement:
--   The Lim construction uses the pow Sat U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/SlopeTestRemainingChoices.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/SlopeTestRemainingChoices.lean#L109-L116

import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWU4OfLimWU3
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatWDCharPolChars
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApartOfNotMem
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueSplitPlaceComponentDefiniteUnitary
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesSatakeParameters
import Definitions.hex_6d.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_SlopeTestRemainingChoices
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_2b.hex_f4.Thm_GlobalTheory_HCKTypes_Rel_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL GlobalTheory.CongL
open Polynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Lim

theorem UpperTheory.Gal.Lim.powSatU_eq {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {U : Submodule ℂ (UA E a → ℂ)} (hU : IsAutRepU U)
    {w : HeightOneSpectrum (𝓞 E)} (hw : IsSplitAt w) {B : Multiset ℂˣ} (hB : SatU U w B) (n : ℤ) :
    PowSatU U w n = ((UpperTheory.V.Af.algSat a (normV w) B).map fun z => z ^ n).sum := by sorry
