-- Prove2me | Theorems.hex_0d.hex_9d.Thm_BookProof_WallEsaBddBelow_scalaronPlus_esa
-- name    : BookProof.WallEsaBddBelow.scalaronPlus_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T11:56:59.733662+00:00
-- url     : https://prove2.me/theorems/0d9d3739-5bbf-430b-8eaf-857939a1ce51
-- title:
--   `BookProof.WallEsaBddBelow.scalaronPlus_esa` {M alpha : ℝ} (halpha : 0 < alpha) (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) {c : ℝ} (hWc : ∀ x, -c ≤ W x) :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterWallEsaBddBelow`.
--
--   `BookProof.WallEsaBddBelow.scalaronPlus_esa` {M alpha : ℝ} (halpha : 0 < alpha) (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) {c : ℝ} (hWc : ∀ x, -c ≤ W x) : EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam (fun phi => BookProof.Starobinsky.starobinskyV M alpha phi + W phi) ((BookProof.ScalaronEsa.contDiff_starobinskyV M alpha).add hW))
--
--   Formalization note: Lean 4 identifier `BookProof.WallEsaBddBelow.scalaronPlus_esa`.

-- Generated from ChapterWallEsaBddBelow.lean — theorem BookProof.WallEsaBddBelow.scalaronPlus_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_85.hex_0c.Def_ChapterKatoRellichDeficiency
import Definitions.hex_c1.hex_a9.Def_ChapterKatoRellichDeficiencyCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Theorems.hex_45.hex_df.Thm_BookProof_ScalaronEsa_contDiff_starobinskyV
import Theorems.hex_99.hex_0f.Thm_BookProof_Starobinsky_starobinskyV_nonneg
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.Starobinsky
open BookProof.WallEsaBddBelow



open MeasureTheory SchwartzMap Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.KatoRellich BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.WallEsaBddBelow.scalaronPlus_esa {M alpha : ℝ} (halpha : 0 < alpha) (W : ℝ → ℝ)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) {c : ℝ} (hWc : ∀ x, -c ≤ W x) :
    EssentiallySelfAdjointOn (ccDomain ℝ)
      (wallHam (fun phi => BookProof.Starobinsky.starobinskyV M alpha phi + W phi)
        ((BookProof.ScalaronEsa.contDiff_starobinskyV M alpha).add hW)) := by sorry
