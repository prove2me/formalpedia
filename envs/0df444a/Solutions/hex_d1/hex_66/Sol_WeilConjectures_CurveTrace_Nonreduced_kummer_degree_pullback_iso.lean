-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.kummer_degree_pullback_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:43:55.366721+00:00
-- url     : https://prove2.me/submissions/0b953797-fa8b-4552-8ebb-fe97906d9614

import Mathlib
import Theorems.hex_6a.hex_e1.Thm_WeilConjectures_PoincareDuality_TraceFK_chartH2mu_transfer_degree
import Theorems.hex_1b.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_unit
import Theorems.hex_fa.hex_b9.Thm_WeilConjectures_CurveTrace_Nonreduced_pullbackCoeff_eq_finite_cohomology
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.kummer_degree_pullback_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat (finiteFlatTrace)
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.HigherDirectImage.Curve (H2muEquivZMod)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem cancel_pushforward_iso
    {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {A B : C} {S : D} (m : A ⟶ B) [IsIso m]
    (η : S ⟶ P.obj A) (τ : P.obj A ⟶ S) (h : η ≫ τ = 𝟙 S) :
    (η ≫ P.map m) ≫ P.map (inv m) ≫ τ = 𝟙 S := by
  rw [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    P.map_id, Category.id_comp, h]

private theorem trace_kummer_pullback_iso
    {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (q : ℕ) (z : (mu Y n).H q) :
    let m := flat f (betaMu f n)
    let : IsIso m := chartMuFlat_isIso f c n hζ
    Sheaf.H.map ((finiteFlatTrace f).hom.app (mu Y n)) q
      (Sheaf.H.map ((smallEtalePushforward f).map (inv m)) q
        ((HFiniteEquiv f (mu X n) q).symm (pullbackCoeff f (betaMu f n) q z))) = z := by
  dsimp only
  let m := flat f (betaMu f n)
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app (mu Y n)
  let τ := (finiteFlatTrace f).hom.app (mu Y n)
  have : IsIso m := chartMuFlat_isIso f c n hζ
  have hβ : η ≫ (smallEtalePushforward f).map m = betaMu f n := chartMuFlat_unit f n
  have hrank : η ≫ τ = 𝟙 _ := by
    have h := (finiteFlatTrace f).rank 1 (fun y => by
      rw [Scheme.Hom.finrank_eq_one_of_isIso f]
      rfl) (mu Y n)
    exact h.trans (one_smul ℕ (𝟙 (mu Y n)))
  have hPull : pullbackCoeff f (betaMu f n) q z =
      HFiniteEquiv f (mu X n) q (Sheaf.H.map (betaMu f n) q z) :=
    pullbackCoeff_eq_finite_cohomology f (betaMu f n) q z
  have htrace : betaMu f n ≫ (smallEtalePushforward f).map (inv m) ≫ τ = 𝟙 _ :=
    (congrArg (fun u => u ≫ (smallEtalePushforward f).map (inv m) ≫ τ) hβ.symm).trans
      (cancel_pushforward_iso (smallEtalePushforward f) m η τ hrank)
  change Sheaf.H.map τ q (Sheaf.H.map ((smallEtalePushforward f).map (inv m)) q
    ((HFiniteEquiv f (mu X n) q).symm (pullbackCoeff f (betaMu f n) q z))) = z
  rw [hPull, AddEquiv.symm_apply_apply, ← Sheaf.H.map_comp_apply,
    ← Sheaf.H.map_comp_apply, htrace, Sheaf.H.map_id_apply]

/-- The degree $H^2(\mu_n)\cong\mathbb Z/n$ is invariant under isomorphisms of proper smooth curves -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsIso f] (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k))
    [IsProper cX] [IsProper cY] [SmoothOfRelativeDimension 1 cX]
    [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (z : (mu Y n).H 2) :
    H2muEquivZMod cX n hn (pullbackCoeff f (betaMu f n) 2 z) = H2muEquivZMod cY n hn z := by
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian cY
  have h := chartH2mu_transfer_degree f cX cY hf n hn hζ (pullbackCoeff f (betaMu f n) 2 z)
  dsimp only at h
  rw [trace_kummer_pullback_iso f cY n hζ 2 z] at h
  exact h.symm

end WeilConjectures.CurveTrace.Nonreduced
end

end
