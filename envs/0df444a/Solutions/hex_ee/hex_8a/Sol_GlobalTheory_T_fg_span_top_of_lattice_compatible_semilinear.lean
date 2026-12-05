-- Prove2me | solution 1 for GlobalTheory.T.fg_span_top_of_lattice_compatible_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:01:16.847422+00:00
-- url     : https://prove2.me/submissions/b42b78fa-90ad-444e-b2ef-accce0914337

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FgSpanTopOfLatticeCompatibleSemilinear
import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FgSpanTopOfLatticeCompatibleSemilinearStatement
import Theorems.hex_3d.hex_2c.Thm_GlobalTheory_oLatTie_fg_span_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (σ : K →+* ℂ) {O : Type} [CommRing O] {φO : O →+* ℂ} {W : Type} [AddCommGroup W] [Module ℂ W] (M : Formalism.BasicNotions.Rows.OLat O φO W) (j : (Fin n → K) →ₛₗ[σ] W) (N : Submodule (𝓞 K) (Fin n → K)), (LinearIndependent ℂ fun i => j (Pi.single i 1)) → Formalism.L2.DIV.OLatTie σ M j N → N.FG ∧ Submodule.span K (N : Set (Fin n → K)) = ⊤ := by
  first | exact @GlobalTheory.oLatTie_fg_span_top | exact GlobalTheory.oLatTie_fg_span_top | (intros; apply GlobalTheory.oLatTie_fg_span_top <;> assumption)
