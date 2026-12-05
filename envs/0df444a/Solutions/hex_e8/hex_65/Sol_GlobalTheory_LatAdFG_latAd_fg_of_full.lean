-- Prove2me | solution 1 for GlobalTheory.LatAdFG.latAd_fg_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:37.686398+00:00
-- url     : https://prove2.me/submissions/c61c9386-8832-45f2-9277-c58adc628212

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFull
import Theorems.hex_5d.hex_d3.Thm_GlobalTheory_LatAdFG_latAd_eq_globLat
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatAdFG
namespace GlobalTheory.LatAdFG
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)), Module.Finite (𝓞 E) Lb → Submodule.span E (Lb : Set (Fin N → E)) = ⊤ → ∀ (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), (latAd x Lb).FG := by
  intro F E _ _ _ _ _ N Lb hfin hspan x
  rw [latAd_eq_globLat]
  exact (Formalism.UG.P.global_lattice_isLattice_holds F E (Fin N) Lb hfin hspan x).fg
end GlobalTheory.LatAdFG
