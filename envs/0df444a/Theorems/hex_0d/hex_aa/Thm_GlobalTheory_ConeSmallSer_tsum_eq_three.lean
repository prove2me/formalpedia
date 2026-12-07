-- Prove2me | Theorems.hex_0d.hex_aa.Thm_GlobalTheory_ConeSmallSer_tsum_eq_three
-- name    : GlobalTheory.ConeSmallSer.tsum_eq_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:27:58.447201+00:00
-- url     : https://prove2.me/theorems/0daa87d5-709b-5fa3-82af-582176d5db83
-- title:
--   Cone Small Ser: tsum eq three
-- statement:
--   The Cone Small Ser construction uses the tsum eq three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DisjointLineMid.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DisjointLineMid.lean#L48-L63

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ConeSmallSer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ConeSmallSer.tsum_eq_three (x : Fin n → E) (T : Set (UA σ J)) (f : UA σ J → ℂ) (h : UA σ J)
    (hs : Summable fun t : T => f (t.1 * h)) :
    ∑' t : T, f (t.1 * h) = partSum f (lineSet x T) h + partSum f (midSet x T) h + partSum f (bigSet x T) h := by sorry
