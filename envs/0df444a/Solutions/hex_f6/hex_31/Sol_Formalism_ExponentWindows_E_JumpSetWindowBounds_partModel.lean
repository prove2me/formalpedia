-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.partModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:08.549293+00:00
-- url     : https://prove2.me/submissions/4b87e763-3096-4f80-a284-86252c9e522b

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_7d.hex_b2.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_HK_eq
import Theorems.hex_03.hex_b3.Thm_Formalism_ExponentWindows_E_Prim_ell_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  [NeZero n] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n}
  {ell : ℕ} {H : ℕ → ℕ} {r : ℕ} {S : LevelData L c ell (Formalism.ExponentWindows.abelian₂ B.p H ell) r}
  {LL : Type} [Field LL] [Algebra O LL] {Ks : ℕ → Type} [∀ s, CommRing (Ks s)]
  [∀ s, Algebra LL (Ks s)] {Δ D : Type} [AddCommGroup D] [Module LL D]
  {R : G.LevelModel S LL Ks Δ D} {ϖ : O} {u : Oˣ} {j M g G₀ Sz η : ℕ} {kind : ℕ → Kind}
  {b : ℕ → ℕ} {e : Fin r → V} {lam : Fin r → D} {U : ℕ → Submodule O (Fin r → O)}
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution (hF : FinalLevels L c ell H S R ϖ u j M g G₀ Sz η kind b e lam U) {hh : ℕ}
    (hX : L.Inv X) (hP : ∀ s, L.Inv (B.p s)) (h9 : L.P9)
    (h5 : ∀ s < ell, L.FrobeniusCobounded (c - (s : ZMod n)) (hJ G₀ Sz η (kind s) (b s)))
    (hH : ∀ s < ell, H s = Formalism.ExponentWindows.G.HK g G₀ Sz η (kind s) (b s))
    (hne : algebraMap O LL (B.ℓ : O) ≠ 0)
    (hnum : G.HeightNumerics ell j B.ℓ M g G₀ Sz η hh kind b) :
    G.PrimPartModel L c ell (fun s => hJ G₀ Sz η (kind s) (b s)) H S R ϖ j M g G₀ Sz hh e lam where
  invX := hX
  invP := fun s _ => hP s
  p9 := h9
  p5h := h5
  hh_le := fun s hs => by rw [hH s hs, HK_eq]; omega
  span := hF.span
  mem := hF.mem
  pa1b := hF.pa1b
  locReg := hF.locReg
  k1b := hF.k1b
  unitsAt := hF.unitsAt
  compl := hF.compl
  flDef := hF.flDef
  locLIs := hF.locLIs
  lamInd := hF.lamInd
  ell_ne := hne
  num := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnum
    refine ⟨a1, a2, a3, by rw [hF.η_eq]; exact a4, a5, fun s hs hk => ?_⟩
    rw [hF.kind_eq s hs] at hk
    rw [hF.b_eq s hs]
    exact a6 s hs hk
  H_eq := fun s hs => by rw [hF.kind_eq s hs, hF.b_eq s hs, hF.η_eq]; exact hH s hs
  filt := fun s hs => by
    rw [hF.kind_eq s hs, hF.b_eq s hs, hF.η_eq]
    exact ⟨hF.filt s hs, hF.jumps s hs⟩
end Formalism.ExponentWindows.E.JumpSetWindowBounds
