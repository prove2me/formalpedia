-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.idealId0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:43.087909+00:00
-- url     : https://prove2.me/submissions/dfb43955-1172-4de5-b6c2-a62dcfc2b87f

import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Definitions.hex_b5.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealStmt
import Definitions.hex_4a.hex_26.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealId0
import Theorems.hex_bb.hex_82.Thm_PositivityTheory_ThKG_Loc_Cone_Id_lines
import Theorems.hex_57.hex_3c.Thm_PositivityTheory_ThKG_Loc_Cone_Id_memA
import Theorems.hex_3f.hex_25.Thm_PositivityTheory_ThKG_Loc_Cone_Id_memB
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_b9.hex_bf.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_ne
import Theorems.hex_f1.hex_72.Thm_PositivityTheory_ThK_Vac_sigma_sigma
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution : IdealId0 := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ H H' r s r' s' i j i' j' hB hX hW h h' u hu
  have hσ := PositivityTheory.ThK.Vac.sigma_sigma hB.cm
  obtain ⟨⟨a, a'⟩, b, b'⟩ := lines hB hX hW h h' hσ
  rcases hu with rfl | rfl
  · exact ⟨_, mul_ne_zero a.ne b'.ne, memA a b'⟩
  · exact ⟨_, cj_ne hσ (mul_ne_zero a'.ne b.ne), memB hσ a' b⟩
end PositivityTheory.ThKG.Loc.Cone.Id
