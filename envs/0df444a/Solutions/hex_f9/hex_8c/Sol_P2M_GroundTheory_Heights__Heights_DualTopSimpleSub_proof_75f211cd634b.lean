-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualTopSimpleSub_proof_75f211cd634b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:21.186171+00:00
-- url     : https://prove2.me/submissions/5c86f9ae-b8b3-4188-983e-03e6e9d070e1

import Mathlib
import Definitions.hex_bd.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleSub
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_cd.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleSub
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo NumberField
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace DualTopSimpleSub
theorem _root_.solution (hBasis : DualTopBasisChange.Statement)
    (hStep : DualTopSimpleStacked.Statement) (hDeg : DualStackedDegree.Statement) :
    DualTopSimpleSub.Statement := by
  intro K _ _ i F F' T T' _ _ _ _ b hb b' hb' II hi hII hlt hcov
  have hle := hlt.le
  have hcard : Fintype.card T = Fintype.card T' := by
    rw [DualTopStackedExistence.card_eq_of_bijective b hb, DualTopStackedExistence.card_eq_of_bijective b' hb']
  obtain ⟨b₁, b₁', a, hab⟩ := DualTopStackedExistence.exists_stacked hle b b' hcard
  have hb₁ := DualEmbBijective.proof K i F T' b₁
  have hb₁' := DualEmbBijective.proof K i F' T' b₁'

  have h1 : II Unit (dualBlocks T') (dualIdeal b') i (fun _ => dualLine F'.withStdMetric b' hb') =
      II Unit (dualBlocks T') (dualIdeal b₁') i (fun _ => dualLine F'.withStdMetric b₁' hb₁') :=
    hBasis K i F'.withStdMetric T' T' b₁' hb₁' b' hb' II hi hII
  have h2 : II Unit (dualBlocks T') (dualIdeal b₁) i (fun _ => dualLine F.withStdMetric b₁ hb₁) =
      II Unit (dualBlocks T) (dualIdeal b) i (fun _ => dualLine F.withStdMetric b hb) :=
    hBasis K i F.withStdMetric T T' b hb b₁ hb₁ II hi hII

  have h3 := hStep K i F F' T' b₁ hb₁ b₁' hb₁' a II hi hII hlt hcov hab
  have h4 := hDeg K i F F' T' b₁ b₁' a hle hab
  rw [h1, h3, h2, h4]
end DualTopSimpleSub
end GroundTheory.Heights₂.Heights
