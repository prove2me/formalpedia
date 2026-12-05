-- Prove2me | Theorems.hex_15.hex_79.Thm_GlobalTheory_SplitDetCharF_cutDet_conj
-- name    : GlobalTheory.SplitDetCharF.cutDet_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:24:03.232968+00:00
-- url     : https://prove2.me/theorems/15798dcc-d2ad-52d6-badf-8abee48dd20d
-- title:
--   Split Det Char F: cut Det conj
-- statement:
--   The Split Det Char F construction uses the cut Det conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L304-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L304-L312

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.SplitDetCharF.cutDet_conj (hJ : IsHermND σ J) (ε : AEF F E) (h1 : ε * ε = ε) {e : AEF F E} (he : e * e = e)
    (a1 : ε * e = 0) (a2 : ε * cAF σ e = cAF σ e) {g : GAF σ J} {x : (AEF F E)ˣ} (hg : SuppAtF σ e J g)
    (hx : IsDetAtF σ e J g x) : (cutDet σ J ε h1 g : AEF F E) * cAF σ x = 1 := by sorry
