-- Prove2me | Theorems.hex_47.hex_66.Thm_Formalism_L2_Ker_ml_ratio
-- name    : Formalism.L2.Ker.ml_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:01:38.529603+00:00
-- url     : https://prove2.me/theorems/47661691-56bf-5db8-b6db-0f9380bbe895
-- title:
--   Ker: ml ratio
-- statement:
--   The Ker construction uses the ml ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/MlZFacSupport.lean#L175-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/MlZFacSupport.lean#L175-L190

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {n : ℕ}

theorem Formalism.L2.Ker.ml_ratio {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} (hsel : IsSel X sel) (SB : Finset (HeightOneSpectrum (𝓞 X.E)))
    (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
    (hmul : ∀ (P : SB) (a b : X.E), a ≠ 0 → b ≠ 0 → mI P (a * b) = mI P a * mI P b)
    (γ : UF X.E n) (N : Submodule (𝓞 X.E) (Sp X.E n)) (hN : IsSdLat N) (fr : Frs X.E n SB) :
    muInvDet sel SB mU mI (gmap γ.1 N) (fun P => γ.1 * fr P) =
      ((∏ᶠ v, zFac sel SB mU ((LinearEquiv.det γ.1 : X.Eˣ) : X.E) v) * ∏ P : SB, mI P ((LinearEquiv.det γ.1 : X.Eˣ) : X.E)) *
        muInvDet sel SB mU mI N fr := by sorry
