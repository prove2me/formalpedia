-- Prove2me | solution 1 for WeilConjectures.Etale.isFiniteLocallyConstant_pullback_stratum
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:45:41.203549+00:00
-- url     : https://prove2.me/submissions/56a8690c-b15c-4eb0-83f9-78b7375e7afd

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isFiniteLocallyConstant_pullback_stratum`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- Pulling back a stratification along which a sheaf is finite locally constant preserves this property on the pulled-back strata -/
theorem _root_.solution {X Y : Scheme.{u}}
    {F : SmallEtaleAbelianSheaf X} (q : Y ⟶ X) (S : ConstructibleEtaleStratification X)
    (hS : ∀ i : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F))
    (i : (S.pullback q).ι) :
    IsFiniteLocallyConstant
      ((smallEtalePullback ((S.pullback q).map i)).obj ((smallEtalePullback q).obj F)) := by
  change S.ι at i
  change IsFiniteLocallyConstant
    ((smallEtalePullback (Limits.pullback.fst q (S.map i))).obj
      ((smallEtalePullback q).obj F))
  let p := Limits.pullback.snd q (S.map i)
  have hp := isFiniteLocallyConstant_pullback p (hS i)
  let e :
      (smallEtalePullback (Limits.pullback.fst q (S.map i))).obj
          ((smallEtalePullback q).obj F) ≅
        (smallEtalePullback p).obj ((smallEtalePullback (S.map i)).obj F) := by
    have hc : Limits.pullback.fst q (S.map i) ≫ q = p ≫ S.map i :=
      Limits.pullback.condition
    let e₁ := ((smallEtalePullbackComp (Limits.pullback.fst q (S.map i)) q).app F).symm
    rw [hc] at e₁
    exact e₁ ≪≫ (smallEtalePullbackComp p (S.map i)).app F
  exact (isFiniteLocallyConstant_iso e).mpr hp

variable {X : Scheme.{u}}

variable (V : X.Opens)

variable [QuasiSeparatedSpace X]

end WeilConjectures.Etale
end

end
