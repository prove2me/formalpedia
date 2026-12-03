-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_eq_0b2ef9fd3fc5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:44.44985+00:00
-- url     : https://prove2.me/submissions/b2cd51f0-aa1e-4651-9084-856e26ac1cda

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
import Theorems.hex_c1.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_fubiniStudyBundle_3bc9e4ed6b86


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
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)
namespace GroundTheory.Heights₂.Heights.ProjectiveLineSections
theorem _root_.solution (n : ℕ) (σ : ℚ →+* ℂ) (t u : Fibre σ ((self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 n))) :
    ((bundle hfin hl2 hflat hred hf hc hs hci n).metric.form σ).inner t u =
      fubiniStudyL2Inner ℚ n (CP.fsMeasure 1) σ t u := by
  have := (hfin ℚ 1 (self (𝓞 ℚ) 1) (hflat (𝓞 ℚ) 1) (fsBundle hf hc n).L (fsBundle hf hc n).invertible).1
  have := (hfin ℚ 1 (self (𝓞 ℚ) 1) (hflat (𝓞 ℚ) 1) (fsBundle hf hc n).L (fsBundle hf hc n).invertible).2
  rw [← l2Inner_fubiniStudyBundle hf hc n (CP.fsMeasure 1) σ t u]
  exact Classical.choose_spec (hl2 ℚ 1 (self (𝓞 ℚ) 1) (hflat (𝓞 ℚ) 1) (hred (𝓞 ℚ) 1)
    (fsBundle hf hc n) (fsPointMeasures ℚ 1 hs hci)) σ t u
end GroundTheory.Heights₂.Heights.ProjectiveLineSections
