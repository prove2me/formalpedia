-- Prove2me | Theorems.hex_0e.hex_2c.Thm_Formalism_IndefR_Mi_s_entry_le
-- name    : Formalism.IndefR.Mi.s_entry_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:06.538221+00:00
-- url     : https://prove2.me/theorems/0e2cd119-5323-5c3a-8cd4-395945c7a451
-- title:
--   Mi: s entry le
-- statement:
--   The Mi construction uses the s entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L37-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L37-L80

import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7}
variable {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V} {s : GA D A →* GA D T}
set_option maxHeartbeats 2000000

theorem Formalism.IndefR.Mi.s_entry_le (θ : InfFam D) (hι : HSpace.IsIsomEmb A T ι) (hemb : IsEmbHom ι s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : GA D A) (τ : D.what₂.Tau) (b : ℝ), 0 ≤ b →
      (∀ k l, ‖θ τ (infPart D (mt A h k l))‖ ≤ b) → ∀ i j, ‖θ τ (infPart D (mt T (s h) i j))‖ ≤ C * (b + 1) := by sorry
