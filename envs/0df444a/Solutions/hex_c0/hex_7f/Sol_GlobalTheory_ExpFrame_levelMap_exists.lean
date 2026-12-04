-- Prove2me | solution 1 for GlobalTheory.ExpFrame.levelMap_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:25.786758+00:00
-- url     : https://prove2.me/submissions/74000572-9b95-47fb-8924-74574bb0b323

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ExpFrame
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (F : Frame l ι N) (lam : ι → ℕ → ℕ), ∃ (jK : F.K →* alg F.O N lam), F.IsJ lam jK := by
  intro l _ ι _ _ N F lam
  exact ⟨GlobalTheory.ExpFrame.LevelMap.jK F lam, fun κ => rfl⟩
end GlobalTheory.ExpFrame
