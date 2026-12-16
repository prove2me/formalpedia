-- Prove2me | Theorems.hex_2f.hex_bd.Thm_GlobalTheory_MumBil_exists_generator_lambda_linear_first_position
-- name    : GlobalTheory.MumBil.exists_generator_lambda_linear_first_position
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:28:31.162511+00:00
-- url     : https://prove2.me/theorems/2fbd15de-7a6e-5196-90b4-c0b93865b196
-- title:
--   Mum Bil: exists generator lambda linear first position
-- statement:
--   The Mum Bil construction uses the exists generator lambda linear first position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L158-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L158-L205

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem GlobalTheory.MumBil.exists_generator_lambda_linear_first_position (hB : D.TauBimult) {T : Over (Spec (CommRingCat.of R))} : ∀ {r : ℕ} (p : Fin r → (T ⟶ D.P.A))
    (m : Fin r → ℤ) (u : T ⟶ D.P.A),
    ∃ t : LB.Gen (LB.LinComb D.P.L (Sum.elim (GlobalTheory.PolDeg.lamPts (∏ k, p k ^ m k) u)
      (fun q : Fin r × Fin 4 => GlobalTheory.PolDeg.lamPts (p q.1) u q.2)) (Sum.elim Oε (fun q : Fin r × Fin 4 => -(m q.1 * Oε q.2)))),
      t.IsGen ∧ ∀ (ρ : TK R ⟶ T) (y : Fin r → D.X) (b : D.X), (∀ k, ρ ≫ p k = DVR.cP D (TK R) (y k)) →
        ρ ≫ u = DVR.cP D (TK R) b → ∀ (z : (TK R).left) (J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι),
        Good D.P.L z J → val t ρ.left z J =
          (val (D.tau (∑ k, m k • y k) b) (𝟙 _) z J)⁻¹ * ∏ k, val (D.tau (y k) b) (𝟙 _) z J ^ m k := by sorry
