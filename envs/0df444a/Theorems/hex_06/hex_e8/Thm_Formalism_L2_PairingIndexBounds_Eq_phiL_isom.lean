-- Prove2me | Theorems.hex_06.hex_e8.Thm_Formalism_L2_PairingIndexBounds_Eq_phiL_isom
-- name    : Formalism.L2.PairingIndexBounds.Eq.phiL_isom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:55:24.34698+00:00
-- url     : https://prove2.me/theorems/06e8d6e6-31bc-5bd1-b905-c7dfcd4190b3
-- title:
--   Eq: phi L isom
-- statement:
--   The Eq construction uses the phi L isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/GMConjTranspose.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/GMConjTranspose.lean#L82-L92

import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7}
variable {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)

theorem Formalism.L2.PairingIndexBounds.Eq.phiL_isom (h1 h2 h1' h2') (A : ℝ) :
    IsIsom (Ker.formV A D.what₂.Tau N N') (Ker.formV A D.what₂.Tau N N')
      ((phiL γ γ' h1 h2 h1' h2' : TaylorLogMetric.VC D N N' ≃ₗ[ℂ] TaylorLogMetric.VC D N N') : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N') := by sorry
