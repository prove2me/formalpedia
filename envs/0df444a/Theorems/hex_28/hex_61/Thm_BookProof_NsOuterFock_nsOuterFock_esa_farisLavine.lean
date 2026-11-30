-- Prove2me | Theorems.hex_28.hex_61.Thm_BookProof_NsOuterFock_nsOuterFock_esa_farisLavine
-- name    : BookProof.NsOuterFock.nsOuterFock_esa_farisLavine
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-04T22:54:46.73558+00:00
-- url     : https://prove2.me/theorems/2861a5aa-c0c5-4134-ac53-cc7b4e4a9f5e
-- title:
--   `BookProof.NsOuterFock.nsOuterFock_esa_farisLavine` : EssentiallySelfAdjointOn (outerFriedDom (nsFamily hB hbv hnu hlam hmu hgg).dim) (dsFibOp (fun n : ℕ => harmFried ((nsFamily hB
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.nsOuterFock_esa_farisLavine` : EssentiallySelfAdjointOn (outerFriedDom (nsFamily hB hbv hnu hlam hmu hgg).dim) (dsFibOp (fun n : ℕ => harmFried ((nsFamily hB hbv hnu hlam hmu hgg).dim n)) (nsFamily hB hbv hnu hlam hmu hgg).secExt (nsFamily hB hbv hnu hlam hmu hgg).flK (nsFamily hB hbv hnu hlam hmu hgg).secExt_rel) ∧ ∀ x : outerCore (nsFamily hB hbv hnu hlam hmu hgg).dim, ∃ h : (x : outerFock (nsFamily hB hbv hnu hlam hmu hgg).dim) ∈ outerFriedDom (nsFamily hB hbv hnu hlam hmu hgg).dim, dsFibOp (fun n : ℕ => harmFried ((nsFamily hB hbv hnu hlam hmu hgg).dim n)) (nsFamily hB hbv hnu hlam hmu hgg).secExt (nsFamily hB hbv hnu hlam hmu hgg).flK (nsFamily hB hbv hnu hlam hmu hgg).secExt_rel ⟨(x : outerFock (nsFamily hB hbv hnu hlam hmu hgg).dim), h⟩ = (nsFamily hB hbv hnu hlam hmu hgg).outerHam x
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.nsOuterFock_esa_farisLavine`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.nsOuterFock_esa_farisLavine
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductCore
open BookProof.QgOuterFockFL



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL
open BookProof.SqSumOuterFamily

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)
variable {bv nu lam mu gg}
variable {B : ℝ} (hB : 0 ≤ B) (hbv : ∀ j, |bv j| ≤ B) (hnu : |nu| ≤ B) (hlam : |lam| ≤ B)
  (hmu : |mu| ≤ B) (hgg : |gg| ≤ B)

theorem BookProof.NsOuterFock.nsOuterFock_esa_farisLavine :
    EssentiallySelfAdjointOn
        (outerFriedDom (nsFamily hB hbv hnu hlam hmu hgg).dim)
        (dsFibOp (fun n : ℕ => harmFried ((nsFamily hB hbv hnu hlam hmu hgg).dim n))
          (nsFamily hB hbv hnu hlam hmu hgg).secExt
          (nsFamily hB hbv hnu hlam hmu hgg).flK
          (nsFamily hB hbv hnu hlam hmu hgg).secExt_rel) ∧
      ∀ x : outerCore (nsFamily hB hbv hnu hlam hmu hgg).dim,
        ∃ h : (x : outerFock (nsFamily hB hbv hnu hlam hmu hgg).dim)
            ∈ outerFriedDom (nsFamily hB hbv hnu hlam hmu hgg).dim,
          dsFibOp (fun n : ℕ => harmFried ((nsFamily hB hbv hnu hlam hmu hgg).dim n))
              (nsFamily hB hbv hnu hlam hmu hgg).secExt
              (nsFamily hB hbv hnu hlam hmu hgg).flK
              (nsFamily hB hbv hnu hlam hmu hgg).secExt_rel
              ⟨(x : outerFock (nsFamily hB hbv hnu hlam hmu hgg).dim), h⟩
            = (nsFamily hB hbv hnu hlam hmu hgg).outerHam x := by sorry
