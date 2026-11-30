-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.sum_dual_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:57:03.980413+00:00
-- url     : https://prove2.me/submissions/5d43cf3f-959f-44d0-817d-a069f7f0eb0b

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_ne
import Theorems.hex_91.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_mem_eigSp_iff_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
omit [Fintype (E →+* L)] [CharZero L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution [DecidableEq (E →+* L)] (t u : E →+* L) :
    ∑ k, t (HT.dualInt E k) * u ((RingOfIntegers.basis E k : 𝓞 E) : E) = if t = u then 1 else 0 := by
  let ρ' : 𝓞 E →+* Module.End L L :=
    (algebraMap L (Module.End L L)).comp (u.comp (algebraMap (𝓞 E) E))
  have hρ : ∀ (o : 𝓞 E) (y : L), ρ' o y = u (o : E) * y := fun o y => by
    simp [ρ', Module.algebraMap_end_apply]
  have h1 : (1 : L) ∈ HT.eigSp ρ' u := by
    rw [HT.ProjEig.mem_eigSp_iff_apply]
    intro a
    simp [hρ]
  have h2 : HT.eigProj ρ' t 1 =
      ∑ k, t (HT.dualInt E k) * u ((RingOfIntegers.basis E k : 𝓞 E) : E) := by
    simp [HT.eigProj, LinearMap.sum_apply, hρ]
  rw [← h2]
  split_ifs with h
  · subst h
    exact HT.LatBasic.eigProj_of_mem h1
  · exact HT.LatBasic.eigProj_of_ne h h1
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
