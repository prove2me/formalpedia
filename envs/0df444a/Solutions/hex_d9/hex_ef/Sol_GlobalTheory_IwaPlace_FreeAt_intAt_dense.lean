-- Prove2me | solution 1 for GlobalTheory.IwaPlace.FreeAt.intAt_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:58:18.907752+00:00
-- url     : https://prove2.me/submissions/984942f1-68e1-4368-a1a4-6c524611c644

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Theorems.hex_e3.hex_69.Thm_GlobalTheory_IwaPlace_FreeAt_finPart_finIn
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_IwaPlace_FreeAt_idem_mul_incA
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_IwaPlace_FreeAt_intAE_dense
import Theorems.hex_ce.hex_15.Thm_GlobalTheory_FinPlLoc_eq_finIn
import Theorems.hex_bd.hex_c5.Thm_GlobalTheory_FinPlLoc_finIn_tmul
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_d2.hex_93.Thm_GlobalTheory_FinPlLoc_infPart_of_idAt
import Theorems.hex_1d.hex_f4.Thm_GlobalTheory_FinPlLoc_pairA_mul
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace
open GlobalTheory.FinPlLoc
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.FreeAt
variable {D : D7}
namespace GlobalTheory.IwaPlace.FreeAt
theorem _root_.solution (P : Pl D → Prop) (T : ℕ) (hT : 0 < T) (a : AE D) (ha : a ∈ intAt D P) :
    ∃ u : 𝓞 D.host.E, ∃ z ∈ intAt D P, a = idem D P * incA D u + T * z := by
  obtain ⟨u, w, hw, e⟩ := intAE_dense T hT ha.2
  refine ⟨u, idem D P * finIn D w, ⟨Ideal.mul_mem_right _ _ (idem_mem_idAt P), ?_⟩, ?_⟩
  · rw [map_mul, finPart_finIn]
    exact FrameLat.mul_mem_intAE (idem_mem_intAt P).2 hw
  · have h1 : idem D P * a = a := (mem_idAt_iff P a).1 ha.1
    have h2 : a = finIn D (finPart D a) := eq_finIn (infPart_of_idAt ha.1)
    have h3 : idem D P * finIn D ((1 : Af D.host.F) ⊗ₜ[D.host.F] (u : D.host.E)) = idem D P * incA D u := by
      rw [idem_mul_incA, finIn_tmul]
      unfold idem
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← pairA_mul, mul_one, one_mul]
    rw [e, map_add, map_nsmul, nsmul_eq_mul] at h2
    rw [← h3, ← h1]
    conv_lhs => rw [h2]
    ring
end GlobalTheory.IwaPlace.FreeAt
