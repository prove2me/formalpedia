-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.nb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:18.167683+00:00
-- url     : https://prove2.me/submissions/d71144b6-bf1a-4172-b4f1-e90aa59680ca

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_4b.hex_10.Thm_Formalism_ExponentWindows_G_BR_shift_iff
import Theorems.hex_88.hex_76.Thm_Formalism_ExponentWindows_G_BR_cf_Fy_neg
import Theorems.hex_40.hex_08.Thm_Formalism_ExponentWindows_G_PT_rho_prod
import Theorems.hex_18.hex_0a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {B : E.Base O}
  {n : ℕ} {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n}
  {ell : ℕ} {H : ℕ → ℕ} {r : ℕ} {S : E.LevelData L c ell (abelian₂ B.p H ell) r} {LL : Type} [Field LL]
  [Algebra O LL] {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D] {R : LevelModel S LL Ks Δ D} {η : ℕ} {kind : ℕ → Kind}
  {b : ℕ → ℕ} {lam : Fin r → D} {U : ℕ → Submodule O (Fin r → O)}
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (h : BridgeItems R ϖ η kind b lam U) {s : ℕ} (hs : s < ell)
    (y : Fin r → PowerSeries O) (m m' : ℕ)
    (hX : ∀ i : ℤ, 0 ≤ i → NbK (kind s) (b s) (UOf (kind s) (b s) η (R.Fil s)) (i - H s) =
      St m m' (UOf (kind s) (b s) η (R.Fil s)) i) :
    S.locL s y ∈ S.Nb s ↔
      FA LL lam (R.ρ s) y ∈ Xi (Ks s) (St m m' (UOf (kind s) (b s) η (R.Fil s))) := by
  obtain ⟨εΛ, hΛ⟩ := rho_prod R h.k1b h.unitsAt s hs H
  have hF : HahnSeries.ofPowerSeries ℤ (Ks s) ((εΛ : PowerSeries (Ks s)) * PowerSeries.X ^ H s) •
      R.pr s (S.locL s y) = FA LL lam (R.ρ s) y := by
    rw [← hΛ, ← R.pr_smul]
    exact h.locLIs s hs y
  rw [R.mem_Nb s hs, h.kind_eq s hs, h.b_eq s hs, h.η_eq,
    ← shift_iff (nbK_mono (kind s) (b s) (Int.natCast_nonneg _) _) εΛ (H s), hF]
  constructor
  · intro h1 i
    by_cases hi : 0 ≤ i
    · rw [← hX i hi]
      exact h1 i
    · rw [FA, cf_Fy_neg lam _ (by omega)]
      exact Submodule.zero_mem _
  · intro h1 i
    by_cases hi : 0 ≤ i
    · change _ ∈ (NbK (kind s) (b s) (UOf (kind s) (b s) η (R.Fil s)) (i - H s)).baseChange (Ks s)
      rw [hX i hi]
      exact h1 i
    · rw [FA, cf_Fy_neg lam _ (by omega)]
      exact Submodule.zero_mem _
end Formalism.ExponentWindows.G.BR
