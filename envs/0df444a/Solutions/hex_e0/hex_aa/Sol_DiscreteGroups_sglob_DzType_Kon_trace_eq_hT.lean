-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.trace_eq_hT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:26:47.616369+00:00
-- url     : https://prove2.me/submissions/8696be2b-349d-457b-8a84-13243d7acad0

import Mathlib
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_fd.hex_ba.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKLink

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.GLq
open scoped IntermediateField
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {g n : ℕ} [Fact g.Prime] {K : Type} [Field K] [Algebra (ZMod g) K]
    [FiniteDimensional (ZMod g) K] (hfr : Module.finrank (ZMod g) K = n)
    (ι : K →ₐ[ZMod g] AlgebraicClosure (ZMod g)) (ψ : ZMod g → ℂ) (z : K) :
    hT n ψ (ι z) = ψ (Algebra.trace (ZMod g) K z) := by
  unfold hT
  rw [minpoly.algHom_eq ι ι.injective z, trace_eq_finrank_mul_minpoly_nextCoeff]
  have hint : IsIntegral (ZMod g) z := Algebra.IsIntegral.isIntegral z
  have hfd : Module.finrank (ZMod g) (ZMod g)⟮z⟯ = (minpoly (ZMod g) z).natDegree :=
    IntermediateField.adjoin.finrank hint
  have htow := Module.finrank_mul_finrank (ZMod g) (ZMod g)⟮z⟯ K
  rw [hfd, hfr] at htow
  have hd1 : 0 < (minpoly (ZMod g) z).natDegree := minpoly.natDegree_pos hint
  have hr : n / (minpoly (ZMod g) z).natDegree = Module.finrank (ZMod g)⟮z⟯ K := by
    rw [← htow, Nat.mul_div_cancel_left _ hd1]
  rw [hr, (minpoly.monic hint).nextCoeff_pow, nsmul_eq_mul]
  congr 1
  ring
end DiscreteGroups.sglob.DzType.Kon
