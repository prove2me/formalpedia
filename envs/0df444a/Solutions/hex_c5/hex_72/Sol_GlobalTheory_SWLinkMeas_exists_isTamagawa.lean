-- Prove2me | solution 1 for GlobalTheory.SWLinkMeas.exists_isTamagawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:52.225428+00:00
-- url     : https://prove2.me/submissions/fd99982c-8b59-46f2-9944-0b730d064bf0

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaMeasureMatrixAdeles
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_SWLinkMeas_map_covol
import Theorems.hex_76.hex_76.Thm_GlobalTheory_SWLinkMeas_continuous_coord
import Theorems.hex_50.hex_70.Thm_GlobalTheory_SWLinkMeas_continuous_coordL_symm
import Theorems.hex_5b.hex_a8.Thm_GlobalTheory_SWLinkMeas_mem_ratMx_iff
import Theorems.hex_42.hex_25.Thm_GlobalTheory_CuspRep_InfType_continuous_coord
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLinkMeas
variable {D : D7} {m n d : ℕ}
namespace GlobalTheory.SWLinkMeas
theorem _root_.solution : ∀ (D : D7) (m n d : ℕ) (ε : Module.Basis (Fin d) D.host.F D.host.E) (μ : Measure (Mx D m n)) (𝓕 : Set (Mx D m n)), IsCovolOne (ratMx D m n) μ 𝓕 → ∀ [MeasurableSpace (Fin m × Fin n × Fin d → AF D.host.F)] [BorelSpace (Fin m × Fin n × Fin d → AF D.host.F)], ∃ μ' : Measure (Fin m × Fin n × Fin d → AF D.host.F), IsTamagawa D.host.F (Fin m × Fin n × Fin d) μ' ∧ ∀ f : (Fin m × Fin n × Fin d → AF D.host.F) → ℂ, ∫ y, f y ∂μ' = ∫ x, f (coord ε x) ∂μ := by
  intro D m n d ε μ 𝓕 h _ _
  haveI : BorelSpace (Mx D m n) := ⟨rfl⟩
  exact map_covol (coordL ε m n).toAddEquiv (continuous_coord ε) (continuous_coordL_symm ε) (ratMx D m n) _
    (mem_ratMx_iff ε) μ 𝓕 h.1 h.2.1 h.2.2
end GlobalTheory.SWLinkMeas
