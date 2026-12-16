-- Prove2me | Theorems.hex_2b.hex_1f.Thm_GlobalTheory_NonFieldType_productClauseX
-- name    : GlobalTheory.NonFieldType.productClauseX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:07:55.686872+00:00
-- url     : https://prove2.me/theorems/2b1f2f50-6cf1-5405-882e-9d6f0ef24b1f
-- title:
--   Non Field Type: product Clause X
-- statement:
--   The Non Field Type construction uses the product Clause X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonFieldTypeVanishingX.lean#L66-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonFieldTypeVanishingX.lean#L66-L98

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_72.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTermStatement
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishingStatement
import Definitions.hex_a4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EllipticPartStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms (plusAlg genAlg)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH NoFixed radical)
open GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.NonFieldType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
set_option maxHeartbeats 4000000

theorem GlobalTheory.NonFieldType.productClauseX {S : D.what₂.Tau → SPar} {M : DSModel V S} {T : TypeDataG V} {U : AuxiliaryPlaceHermitianSpace V}
    {μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)} {μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)}
    {μ : Measure (GA D V)} (hμ : IsRestrictedProd D.sp.cm.sig V.gram (frameLat V) μa μf μ)
    {fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ} {ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ}
    (ha : IsTestArchGX M μa fa) (hf : IsTestFin T U μf ff)
    {γ : GRat D.sp.cm.sig V.gram} (hγ : IsNonFieldAniso D.sp.cm.sig V.gram γ.1.1) :
    ProductClause μa μf μ fa ff (ratEmb D.sp.cm.sig V.gram γ) := by sorry
