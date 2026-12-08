-- Prove2me | solution 1 for DaviesMFHeis.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:02:11.595992+00:00
-- url     : https://prove2.me/submissions/7c1c29c4-9429-40d1-9f33-d83e6d84b1e9

import Mathlib
import Definitions.hex_29.hex_04.Def_DaviesMFHeis_Rep

namespace DaviesMFHeis

theorem dv_lemma_A_1 {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : RepGQML.IsUnitaryRep R)
    (W : Submodule ℂ V) (hW : IsInvariant R W) : IsInvariant R Wᗮ := by
  intro g v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  have hback : R g (R g⁻¹ w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← hback, hR g (R g⁻¹ w) v]
  exact hv _ (hW g⁻¹ w hw)

end DaviesMFHeis

theorem solution {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : RepGQML.IsUnitaryRep R)
    (W : Submodule ℂ V) (hW : DaviesMFHeis.IsInvariant R W) : DaviesMFHeis.IsInvariant R Wᗮ :=
  DaviesMFHeis.dv_lemma_A_1 R hR W hW
