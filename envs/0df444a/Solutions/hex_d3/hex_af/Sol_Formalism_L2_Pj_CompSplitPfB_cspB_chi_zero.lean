-- Prove2me | solution 1 for Formalism.L2.Pj.CompSplitPfB.cspB_chi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:31:16.75908+00:00
-- url     : https://prove2.me/submissions/c89d4fb1-7762-40b4-a6f9-5a6d3e891718

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)
namespace Formalism.L2.Pj.CompSplitPfB
theorem _root_.solution {r : ℕ} (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) : X.χ 0 γ = 1 := by
  have h1 : X.χ 0 γ = X.χ 0 γ * X.χ 0 γ := by
    have h3 := X.χ_add 0 0 γ hγ
    rwa [add_zero] at h3
  obtain ⟨n, hn, hpow⟩ := X.χ_fin 0
  have hne : X.χ 0 γ ≠ 0 := by
    intro h0
    have h4 := hpow γ hγ
    rw [h0, zero_pow hn.ne'] at h4
    exact zero_ne_one h4
  have h2 : X.χ 0 γ * (X.χ 0 γ - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hne
  · exact sub_eq_zero.mp h
end Formalism.L2.Pj.CompSplitPfB
