-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.mem_bB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:25.242181+00:00
-- url     : https://prove2.me/submissions/067d6957-12ed-49ed-83c5-35be93e64cad

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_5a.hex_1a.Thm_Formalism_L2_KerInert_IntTens_sglB_smulE
import Theorems.hex_13.hex_54.Thm_Formalism_L2_KerInert_IntTens_sglB_YY
import Theorems.hex_f5.hex_58.Thm_Formalism_L2_KerInert_IntTens_bB_eIdx
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution {r : ℕ} (p : ℕ) (b : Fin r → Matrix (Fin m') (Fin m) D.host.E)
    (hb : ∀ k, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) • b k ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D m) (Formalism.MainNotions.StandardLatticesGL3.stdL D m'))
    (q : Fin (n' * n * r)) :
    ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) • bB (D := D) eR eC b q ∈
      YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') := by
  obtain ⟨⟨⟨I, J⟩, k⟩, rfl⟩ := (eIdx n' n r).surjective q
  obtain ⟨s, hs, hsb⟩ := hb k
  refine ⟨s, hs, ?_⟩
  rw [bB_eIdx, ← sglB_smulE]
  exact sglB_YY eR eC I J _ hsb
end Formalism.L2.KerInert.IntTens
