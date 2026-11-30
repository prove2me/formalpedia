-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualTopSubLattice_proof_3ee263eae249
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:51.271065+00:00
-- url     : https://prove2.me/submissions/aeb5b805-de1c-4e4c-8467-719824e3d329

import Mathlib
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSubLattice
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_43.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopStacked
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_66.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSubLattice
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
namespace DualTopSubLattice
theorem _root_.solution (hBasis : DualTopBasisChange.Statement)
    (hStacked : DualTopStacked.Statement) (hDeg : DualStackedDegree.Statement) :
    DualTopSubLattice.Statement := by
  intro K _ _ i F F' T T' _ _ _ _ b hb b' hb' II hi hII hle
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

  have h3 := hStacked K i F F' T' b₁ hb₁ b₁' hb₁' a II hi hII hle hab
  have h4 := hDeg K i F F' T' b₁ b₁' a hle hab
  rw [h1, h3, h2, h4]
end DualTopSubLattice
end GroundTheory.Heights₂.Heights
