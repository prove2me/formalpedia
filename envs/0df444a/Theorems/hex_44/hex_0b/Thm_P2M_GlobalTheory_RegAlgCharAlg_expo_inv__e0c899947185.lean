-- Prove2me | Theorems.hex_44.hex_0b.Thm_P2M_GlobalTheory_RegAlgCharAlg_expo_inv__e0c899947185
-- name    : P2M_GlobalTheory_RegAlgCharAlg_expo_inv__e0c899947185
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:07:46.253654+00:00
-- url     : https://prove2.me/theorems/440b3fe6-5ba1-51c3-936a-d833dea0ee89
-- title:
--   P2 M Global Theory Reg Alg Char Alg expo inv  e0c899947185: P2 M Global Theory Reg Alg Char Alg expo inv  e0c899947185
-- statement:
--   The P2 M Global Theory Reg Alg Char Alg expo inv  e0c899947185 construction uses the P2 M Global Theory Reg Alg Char Alg expo inv  e0c899947185 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfRegularAlgebraicPolarizedP.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfRegularAlgebraicPolarizedP.lean#L31-L35

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_9d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfCharConjEmbeddingNegOfInvariantPairingStatement
import Definitions.hex_4f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharRealSubfieldAlgebraicOfCompNormIntegralStatement
import Definitions.hex_66.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfRegularAlgebraicPolarizedP
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.Published GlobalTheory.TheRec GlobalTheory.ContraPair
noncomputable section
open GlobalTheory GlobalTheory.RegAlgCharAlg

theorem P2M_GlobalTheory_RegAlgCharAlg_expo_inv__e0c899947185 {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (χ : HChar E) (τ : E →+* ℂ) :
    expo χ⁻¹ τ = -expo χ τ := by sorry

alias «GlobalTheory».«RegAlgCharAlg».«expo_inv'» := P2M_GlobalTheory_RegAlgCharAlg_expo_inv__e0c899947185
