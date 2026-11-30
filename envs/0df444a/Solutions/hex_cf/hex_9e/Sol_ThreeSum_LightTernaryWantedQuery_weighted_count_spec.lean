-- Prove2me | solution 1 for ThreeSum.LightTernaryWantedQuery.weighted_count_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:22:03.082803+00:00
-- url     : https://prove2.me/submissions/0ab1e4ca-f9be-4a26-ba46-e3a0c65b7932

import Definitions.hex_59.hex_ae.Def_Submission_ThreeSum_LightTernaryNearPair
import Definitions.hex_0a.hex_24.Def_Submission_ThreeSum_LightTernaryFrozenQueryPhysical
import Definitions.hex_44.hex_21.Def_Submission_ThreeSum_LightTernaryBankAssembly
import Definitions.hex_52.hex_3f.Def_Submission_ThreeSum_LightTernaryWantedQuery
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_07.hex_9b.Thm_Light_MatAt_keep
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_0a.hex_8f.Thm_Light_SegN_keep
import Theorems.hex_db.hex_8e.Thm_Light_Seg_keep
import Theorems.hex_e2.hex_a4.Thm_Light_VecAt_keep
import Theorems.hex_55.hex_00.Thm_ThreeSum_LightTernaryFrozenQuery_stageValue_count


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernaryWantedQuery
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.TernaryBankStageModel
open ThreeSum.LightTernaryNearPair
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightTernaryWantedQuery
theorem _root_.solution {N a b pMain d t : ℕ} (argv : List ℤ) (μ : ℕ→ℤ)
    (f g : TritWord N→ℤ) (Q : TritWord N) (keep : ℕ)
    (hf : ∀ A, f A≠0 → rank A=a) (hg : ∀ B, g B≠0 → rank B=b)
    (hQ : rank Q=a+b)
    (hquery : Meets lim P pMain d argv μ t (fun v ν =>
      v=stageValue N (H (fun A => ThreeSum.TernaryConvolution.factorial A*f A)
        (fun B => ThreeSum.TernaryConvolution.factorial B*g B)) Q ∧ Kept μ ν keep)) :
    Meets lim P pMain d argv μ t (fun v ν =>
      v=ThreeSum.TernaryConvolution.factorial Q*ThreeSum.TernaryConvolution.convolution f g Q ∧
        Kept μ ν keep) := by
  apply hquery.mono le_rfl
  intro v ν hv
  refine ⟨hv.1.trans ?_,hv.2⟩
  exact LightTernaryFrozenQuery.stageValue_count f g hf hg Q hQ
end ThreeSum.LightTernaryWantedQuery
