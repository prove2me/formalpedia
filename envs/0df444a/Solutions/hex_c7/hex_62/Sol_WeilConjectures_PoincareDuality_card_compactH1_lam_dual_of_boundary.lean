-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.card_compactH1_lam_dual_of_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:09.76315+00:00
-- url     : https://prove2.me/submissions/93c4c7ce-2d68-4749-97f0-4298c13e254b

import Mathlib
import Theorems.hex_91.hex_f5.Thm_WeilConjectures_CurveTrace_finite_Hc
import Theorems.hex_cc.hex_9b.Thm_WeilConjectures_PoincareDuality_OpenDivisors_card_open_H_one_mul
import Theorems.hex_41.hex_c2.Thm_WeilConjectures_PoincareDuality_card_compactH_one_mul
import Theorems.hex_dd.hex_d9.Thm_WeilConjectures_PoincareDuality_card_hom_le_of_killed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.card_compactH1_lam_dual_of_boundary`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality

theorem compactH_lam_killed {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (ℓ : ℕ) [Fact ℓ.Prime] (ν q : ℕ)
    (a : SmallEtaleCohomology X ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) q) :
    ℓ ^ (ν + 1) • a = 0 := by
  let F := const (openCompl i).toScheme (Lam.{0} ℓ ν)
  have hF : ℓ ^ (ν + 1) • 𝟙 F = 0 := by
    rw [← ExtQ.F_map_nsmul, ConstKill.lam_nsmul_eq_zero, Functor.map_zero]
  rw [← H_map_nsmul_id, ← CategoryTheory.Functor.map_id, ← Functor.map_nsmul,
    hF, Functor.map_zero, Sheaf.H.map_apply, Ext.mk₀_zero, Ext.comp_zero]

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

/-- Size of the dual of H¹ with compact support, nonempty boundary -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
    [Nonempty (openCompl i).toScheme] [Nonempty Z]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nat.card (SmallEtaleCohomology X ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ≤
      Nat.card (Ext (const (openCompl i).toScheme (Lam.{0} ℓ ν))
        (qSh ℓ (openCompl i).toScheme) 1) := by
  let U := (openCompl i).toScheme
  let j := jCompl i
  haveI : IsIntegral U := isIntegral_of_isOpenImmersion j
  haveI := isLocallyNoetherian_of_curve c
  haveI := compactSpace_of_isProper c
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  haveI : SmoothOfRelativeDimension 1 (j ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))
  let n := ℓ ^ (ν + 1)
  have hpos : 0 < n := pow_pos (Fact.out : ℓ.Prime).pos _
  haveI : NeZero n := ⟨hpos.ne'⟩
  have hn : (n : K) ≠ 0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  let A := Lam.{0} ℓ ν
  let H := SmallEtaleCohomology X ((shriek j).obj (const U A)) 1
  haveI : Finite (CurveTrace.Hc i (const X A) 1) := CurveTrace.finite_Hc c i n hn 1
  haveI : Finite H := (hIso (CurveDu.eUA i A) 1).toEquiv.finite_iff.mpr inferInstance
  have hcard : Nat.card H = Nat.card (Hfin ℓ U ν 1) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    exact (card_compactH_one_mul c i ℓ ν).trans
      (OpenDivisors.card_open_H_one_mul c i ℓ hℓ ν).symm
  rw [Nat.card_congr (extQEquiv ℓ U ν 1).toEquiv, ← hcard]
  exact card_hom_le_of_killed K ℓ ν hn (compactH_lam_killed i ℓ ν 1)

end WeilConjectures.PoincareDuality
end

end
