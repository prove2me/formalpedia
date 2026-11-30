-- Prove2me | solution 1 for BookProof.WallEsaBddBelow.wallHam_stone_flow_of_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-18T06:15:45.846981+00:00
-- url     : https://prove2.me/submissions/a80fe82d-16a6-417a-b8e4-4df6ebc0a751

-- Generated from ChapterWallEsaBddBelow.lean — solution of BookProof.WallEsaBddBelow.wallHam_stone_flow_of_bddBelow
import Mathlib
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Theorems.hex_d4.hex_92.Thm_BookProof_WallEsaBddBelow_wallHam_essentiallySelfAdjoint_of_bddBelow
import Theorems.hex_c6.hex_08.Thm_BookProof_ScalaronEsa_ccDomain_dense
import Theorems.hex_e1.hex_b3.Thm_BookProof_ScalaronWallEsa_wallHam_symmetricOn
import Theorems.hex_eb.hex_79.Thm_BookProof_StoneBridge_exists_stone_flow_of_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_85.hex_0c.Def_ChapterKatoRellichDeficiency
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.WallEsaBddBelow




open MeasureTheory SchwartzMap Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.KatoRellich BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.EsaClosure
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.StoneBridge

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (V : ℝ → ℝ)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) {c : ℝ} (hVc : ∀ x, -c ≤ V x) :
    ∃ (T : UnboundedSelfAdjoint (Lp ℂ 2 (volume : Measure ℝ)))
      (U : ℝ → (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))),
      IsSelfAdjointExtension (wallHam V hV) T.op ∧ IsStoneFlow T U :=
  exists_stone_flow_of_esa _ ccDomain_dense (wallHam_symmetricOn V hV)
    (wallHam_essentiallySelfAdjoint_of_bddBelow V hV hVc)
