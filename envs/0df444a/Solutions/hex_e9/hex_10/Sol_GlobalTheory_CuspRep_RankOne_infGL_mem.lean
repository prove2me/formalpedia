-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.infGL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:12.972608+00:00
-- url     : https://prove2.me/submissions/feadb954-d320-4530-b4bc-a7cf4a5913d4

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_CuspRep_RankOne_obo_det
import Theorems.hex_62.hex_9c.Thm_GlobalTheory_CuspRep_RankOne_lie_scalar
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_CuspRep_RankOne_rt_exp
import Theorems.hex_c9.hex_d6.Thm_GlobalTheory_CuspRep_expU_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution (π : CuspSub E 1) (y : GL (Fin 1) (Cinf E)) : infGL E 1 y ∈ scal π := by
  rw [← obo_det y, ← expU_log (GeneralLinearGroup.det y)]
  obtain ⟨c, hc⟩ := lie_scalar π fun _ _ i => Complex.log ((GeneralLinearGroup.det y : (Cinf E)ˣ).val i)
  exact ⟨_, fun ψ hψ => rt_exp _ c ψ (hc ψ hψ)⟩
end GlobalTheory.CuspRep.RankOne
