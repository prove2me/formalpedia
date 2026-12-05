-- Prove2me | solution 1 for WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:12.457776+00:00
-- url     : https://prove2.me/submissions/b437a336-a087-43c5-b577-db3fe1243195

import Mathlib
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pushforward

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- Pushforward along a quasi-compact morphism preserves torsion sheaves -/
theorem _root_.solution [QuasiCompact g] {F : SmallEtaleAbelianSheaf Y}
    (hF : HenselPair.IsTorsionSheaf F) :
    HenselPair.IsTorsionSheaf ((smallEtalePushforward g).obj F) := by
  let G := (smallEtalePushforward g).obj F
  intro U s
  let R : Sieve U :=
    { arrows := fun V f ↦ ∃ n : ℕ, 0 < n ∧ n • G.obj.map f.op s = 0
      downward_closed := by
        rintro V W f ⟨n, hn, hn'⟩ k
        refine ⟨n, hn, ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, hn', map_zero] }
  refine ⟨R, ?_, fun V f hf ↦ hf⟩
  refine TorsionColim.mem_of_affine R fun W a hW ↦ ?_
  suffices ha : R a by
    rw [Sieve.pullback_eq_top_of_mem R ha]
    exact (Scheme.smallEtaleTopology X).top_mem W
  have : CompactSpace ↥((𝟭 Scheme.{u}).obj W.left) := inferInstanceAs (CompactSpace W.left)
  have : CompactSpace ((smallEtaleBaseChange g).obj W).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst W.hom g)
  exact nsmul_eq_zero_of_compact hF ((smallEtaleBaseChange g).obj W) (G.obj.map a.op s)

end Pushforward

end WeilConjectures.P1Proper.ElemFib
end

end
