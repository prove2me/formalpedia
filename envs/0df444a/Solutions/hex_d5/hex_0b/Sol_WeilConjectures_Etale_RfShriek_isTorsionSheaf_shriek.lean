-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.isTorsionSheaf_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:13.923096+00:00
-- url     : https://prove2.me/submissions/895f7c8a-4bba-450e-88fe-243e86fc3703

import Mathlib
import Definitions.hex_dd.hex_37.Def_WeilConjectures_Etale_TorsionKillingBasic
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.isTorsionSheaf_shriek`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Extension by zero preserves torsion sheaves -/
theorem _root_.solution {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    {F : SmallEtaleAbelianSheaf U} (hF : IsTorsionSheaf F) :
    IsTorsionSheaf ((shriek j).obj F) := by
  let L := shriek j
  obtain ⟨hc⟩ := isColimit_torsCocone hF
  have : PreservesColimitsOfSize.{1, 1} L := (shriekAdj j).leftAdjoint_preservesColimits
  have hc' : IsColimit (L.mapCocone (torsCocone F)) := isColimitOfPreserves L hc
  intro V s
  let R : Sieve V :=
    { arrows := fun W f ↦ ∃ n : ℕ, 0 < n ∧ n • (L.obj F).obj.map f.op s = 0
      downward_closed := by
        rintro W W' f ⟨n, hn, hn'⟩ g
        refine ⟨n, hn, ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, hn', map_zero] }
  refine ⟨R, ?_, fun W f hf ↦ hf⟩
  refine TorsionColim.mem_of_affine R fun W a hW ↦ ?_
  suffices ha : R a by
    rw [Sieve.pullback_eq_top_of_mem R ha]
    exact (Scheme.smallEtaleTopology X).top_mem W
  have hsec : CohColim.SecColim (L.mapCocone (torsCocone F)) W :=
    CohColim.secColim_qcqsL hc' ⟨inferInstance, inferInstance⟩
  obtain ⟨k, t, ht⟩ := CohColim.sec_exists_rep hsec ((L.obj F).obj.map a.op s)
  let N := k.down.factorial
  have hN : 0 < N := Nat.factorial_pos _
  refine ⟨N, hN, ?_⟩
  have h0 : N • 𝟙 (L.obj (LambdaInj.tors F N)) = 0 := TorsionKilling.nsmul_id_map L (nsmul_id_tors F N)
  have ht0 : N • t = 0 := by
    have := nsmul_app (𝟙 (L.obj (LambdaInj.tors F N))) N (op W) t
    rw [h0] at this
    exact this.symm
  have h1 : ((L.mapCocone (torsCocone F)).ι.app k).hom.app (op W) (N • t) = 0 := by
    rw [ht0, map_zero]
  rw [map_nsmul] at h1
  rw [← ht]
  exact h1

end WeilConjectures.Etale.RfShriek
end

end
