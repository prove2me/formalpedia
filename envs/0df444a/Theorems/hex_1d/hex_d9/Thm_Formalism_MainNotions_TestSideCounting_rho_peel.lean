-- Prove2me | Theorems.hex_1d.hex_d9.Thm_Formalism_MainNotions_TestSideCounting_rho_peel
-- name    : Formalism.MainNotions.TestSideCounting.rho_peel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:48:47.269294+00:00
-- url     : https://prove2.me/theorems/1dd9f8fa-afe6-5d9d-adde-0e98419108e2
-- title:
--   Test Side Counting: rho peel
-- statement:
--   The Test Side Counting construction uses the rho peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/VFlatSupported.lean#L69-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/VFlatSupported.lean#L69-L232

import Definitions.hex_f9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DualWeylZeroConst
import Definitions.hex_44.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_VFlatSupported
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (lb_D lb_D_det)
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.TestSideCounting.rho_peel (D : Formalism.BasicNotions.D7) {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ} (r : ℕ)
    (TT : Finset (Fin n')) (d : Fin n' → ℕ) (hd0 : ∀ s, s ∉ TT → d s = 0)
    (rest lam restT lamT sp : Fin n' → Fin (m + 1) → ℤ) (hPl : Peel TT lam lamT sp) (hPr : Peel TT rest restT sp)
    (hdlT : IsDominant lamT) (hdsp : IsDominant sp) (hlam : lam = lamT + sp)
    (hrest : rest = restT + sp) (c0 lossT κ M : ℕ) (hM : ordMax r sp ≤ M) (e : Edge W Qq (m + 1))
    (he : IsEdge p n' r e) (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hT : RhoAtG p n' ι σ w r TT d restT lamT c0 lossT κ e Θ) :
    RhoAtG p n' ι σ w r TT d rest lam c0 (lossT + M) κ e Θ := by sorry
