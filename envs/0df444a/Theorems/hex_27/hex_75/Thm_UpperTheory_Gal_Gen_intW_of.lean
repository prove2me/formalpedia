-- Prove2me | Theorems.hex_27.hex_75.Thm_UpperTheory_Gal_Gen_intW_of
-- name    : UpperTheory.Gal.Gen.intW_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:10.493797+00:00
-- url     : https://prove2.me/theorems/277591a1-5423-50db-97e3-b641e73d127c
-- title:
--   Gen: int W of
-- statement:
--   The Gen construction uses the int W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/BlockBoundAlt.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/BlockBoundAlt.lean#L37-L39

import Definitions.hex_ac.hex_70.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StGlob
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenTyL
import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem UpperTheory.Gal.Gen.intW_of {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} {lam : (E →+* ℂ) → DomWeight a} {w₀ : HeightOneSpectrum (𝓞 E)}
    {f : UA E a →₀ ℂ} (h : IsIntegralOpW ι lam w₀ f) : IntW ι lam f := by sorry
