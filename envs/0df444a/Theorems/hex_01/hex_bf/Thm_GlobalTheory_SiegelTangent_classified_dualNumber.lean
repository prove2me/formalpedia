-- Prove2me | Theorems.hex_01.hex_bf.Thm_GlobalTheory_SiegelTangent_classified_dualNumber
-- name    : GlobalTheory.SiegelTangent.classified_dualNumber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:19:15.700775+00:00
-- url     : https://prove2.me/theorems/01bfb806-6003-5de4-a507-dd734a6aef5c
-- title:
--   Siegel Tangent: classified dual Number
-- statement:
--   The Siegel Tangent construction uses the classified dual Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelObjectDualNumberClassified.lean#L82-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelObjectDualNumberClassified.lean#L82-L111

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_2d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiedOfFaithfullyFlatStatement
import Definitions.hex_dc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPointLiftsToDualNumbersStatement
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldHomFlatSurjective
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_6c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectDualNumberClassified
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegelTangent

theorem GlobalTheory.SiegelTangent.classified_dualNumber : ∀ (g n : ℕ), 1 ≤ g → 3 ≤ n → Odd n → ∀ F : SFam g n (zetaAway n), ∀ (K : Type) [Field K]
    (β : cycAway n →+* DualNumber K) (c : SiegPre g n (zetaAway n) (spMap β)), c.Principal →
    ∃ f : Sp (DualNumber K) ⟶ F.X, f ≫ F.s = spMap β ∧ SiegPB c F.univ f := by sorry
