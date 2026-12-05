-- Prove2me | solution 1 for GlobalTheory.T.adelicPointLattice_fg_of_full
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:15:37.643047+00:00
-- url     : https://prove2.me/submissions/10fbcb2e-752a-4f84-b9dd-24cc6cee685e

import Mathlib
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFull
import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Theorems.hex_e8.hex_65.Thm_GlobalTheory_LatAdFG_latAd_fg_of_full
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
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)), Module.Finite (𝓞 E) Lb → Submodule.span E (Lb : Set (Fin N → E)) = ⊤ → ∀ (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), (latAd x Lb).FG := by
  first | exact @GlobalTheory.LatAdFG.latAd_fg_of_full | exact GlobalTheory.LatAdFG.latAd_fg_of_full | (intros; apply GlobalTheory.LatAdFG.latAd_fg_of_full <;> assumption)
