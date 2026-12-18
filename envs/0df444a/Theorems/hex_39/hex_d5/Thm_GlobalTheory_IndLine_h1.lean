-- Prove2me | Theorems.hex_39.hex_d5.Thm_GlobalTheory_IndLine_h1
-- name    : GlobalTheory.IndLine.h1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:59:36.139715+00:00
-- url     : https://prove2.me/theorems/39d5b799-d356-543c-84f4-e9d7f693389b
-- title:
--   Ind Line: h1
-- statement:
--   The Ind Line construction uses the h1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1A.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1A.lean#L49-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_06.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBIntegralStatement
import Definitions.hex_29.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBRealPlacesStatement
import Definitions.hex_a5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBFiniteStatement
import Definitions.hex_2b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAStatement
import Definitions.hex_2d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAIntegralStatement
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigARealStatement
import Definitions.hex_4e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1A
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.IndLine.h1 : (GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      (∀ v : Pl F, IndLineFin v om om₁ (Rf.p v) (Rf₁.p v) H' X.β ((a : ℝ) / 2)) ∧
        IndLineInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2)) ∧
    (GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a')
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F b a') (Rf₁ : FinMaps F b a'),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      (∀ v : Pl F, IndLineFin v om om₁ (Rf.p v) (Rf₁.p v) H' X.α ((a' : ℝ) / 2)) ∧
        IndLineInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2)) := by sorry
