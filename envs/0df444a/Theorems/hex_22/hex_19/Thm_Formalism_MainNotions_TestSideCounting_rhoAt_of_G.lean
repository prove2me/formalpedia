-- Prove2me | Theorems.hex_22.hex_19.Thm_Formalism_MainNotions_TestSideCounting_rhoAt_of_G
-- name    : Formalism.MainNotions.TestSideCounting.rhoAt_of_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:48:43.770281+00:00
-- url     : https://prove2.me/theorems/2219da36-05a0-5d0e-870f-cb1fe427c995
-- title:
--   Test Side Counting: rho At of G
-- statement:
--   The Test Side Counting construction uses the rho At of G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/VFlatSupported.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/VFlatSupported.lean#L32-L38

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
variable (p n' : ℕ) {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [Field Kf]
  [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) {m : ℕ} (r : ℕ) (TT : Finset (Fin n')) (d : Fin n' → ℕ)
  (rest lam : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.TestSideCounting.rhoAt_of_G (lam0 : Fin n' → Fin (m + 1) → ℤ) (c0 loss : ℕ) (bK : ℝ) (e : Edge W Qq (m + 1))
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) (dT TT lam0)).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) (dT TT lam0))))
    (κ : ℕ) (hκ : (κ : ℝ) ≤ bK)
    (h : RhoAtG p n' ι σ w r TT (dT TT lam0) (restW TT lam0) lam0 c0 loss κ e Θ) :
    RhoAt p n' ι σ w r TT lam0 c0 loss bK e Θ := by sorry
